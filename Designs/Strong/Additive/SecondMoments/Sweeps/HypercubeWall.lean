import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement

/-!
# Hypercube blocks have wall cost `≥ min(|A|, 2^d − |A|)`

Lemma C(d) of `Designs/TwoCopies/note/theorem_v.md`: a block of one layer per dimension of the cube `{0,1}^d`, in any
order of the dimensions, has `wallCost ≥ min(|A|, 2^d − |A|)` at every set `A` (statement `HypercubeWall` of
`HypercubeStatement.lean`).

Proof. A layer is a list of disjoint gates `(x, x ⊕ 2^i)` (`layer_aux`): a path through it makes one conflict per
straddling pair and leaves each pair both-in or both-out. For a list `l` of dimensions, let `Φ_l(V)` be the sum, over
the fibres `F` of the subcube spanned by `l`, of `min(|V ∩ F|, |F| − |V ∩ F|)`. Peeling the first layer of `l` splits
each fibre into two halves, and `min(a + u, 2N − a − u) ≤ (u − a) + 2 min(b, N − b)` whenever `a ≤ b ≤ u ≤ N`
(`step_base`) gives `Φ_{i :: l}(V) ≤ conflicts + Φ_l(V')`, so `Φ_l ≤ minConf` (`phi_le_minConf`). The reverse
orientation is the same statement with every layer reversed.

## Main results

* `hypercubeWall : HypercubeWall`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace Hypercube

/-! ### Layers of disjoint gates -/

section Layer

variable {n : ℕ}

/-- Two gates share no site. -/
def GDisj (e e' : Edge n) : Prop :=
  e.1.1 ≠ e'.1.1 ∧ e.1.1 ≠ e'.1.2 ∧ e.1.2 ≠ e'.1.1 ∧ e.1.2 ≠ e'.1.2

/-- `V'` is an outcome of running the gates of `L` from `V`: sites off the gates are unchanged, and every gate ends
both-in or both-out (unchanged if it was not a conflict). -/
def LOut (L : List (Edge n)) (V V' : Finset (Fin n)) : Prop :=
  (∀ z, (∀ e ∈ L, z ≠ e.1.1 ∧ z ≠ e.1.2) → (z ∈ V' ↔ z ∈ V)) ∧
    ∀ e ∈ L, (e.1.1 ∈ V' ↔ e.1.2 ∈ V') ∧ (¬ IsConflict V e → (e.1.1 ∈ V' ↔ e.1.1 ∈ V))

/-- The number of gates of `L` that are conflicts at `V`. -/
def confCount (L : List (Edge n)) (V : Finset (Fin n)) : ℕ :=
  (L.filter fun e => decide (IsConflict V e)).length

theorem isConflict_iff (V : Finset (Fin n)) (e : Edge n) :
    IsConflict V e ↔ ¬ (e.1.1 ∈ V ↔ e.1.2 ∈ V) := by
  unfold IsConflict; tauto

theorem isConflict_congr {W V : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ W ↔ e.1.1 ∈ V)
    (h2 : e.1.2 ∈ W ↔ e.1.2 ∈ V) : IsConflict W e ↔ IsConflict V e := by
  unfold IsConflict; tauto

theorem layer_aux (L : List (Edge n)) (hL : L.Pairwise GDisj) (B : List (Edge n)) :
    ∀ V : Finset (Fin n), ∃ V', LOut L V V' ∧ confCount L V + minConf B V' ≤ minConf (L ++ B) V := by
  induction L with
  | nil => intro V; exact ⟨V, ⟨fun z _ => Iff.rfl, by simp⟩, by simp [confCount]⟩
  | cons e L ih =>
    intro V
    rw [List.pairwise_cons] at hL
    obtain ⟨hd, hL'⟩ := hL
    by_cases h : IsConflict V e
    · have key : ∃ W : Finset (Fin n), (W = insert e.1.1 (insert e.1.2 V) ∨ W = (V.erase e.1.1).erase e.1.2) ∧
          minConf (L ++ B) W + 1 = minConf ((e :: L) ++ B) V := by
        simp only [List.cons_append, minConf, h, ↓reduceIte]
        rcases le_total (minConf (L ++ B) (insert e.1.1 (insert e.1.2 V)))
          (minConf (L ++ B) ((V.erase e.1.1).erase e.1.2)) with hl | hl
        · exact ⟨_, Or.inl rfl, by rw [min_eq_left hl]; omega⟩
        · exact ⟨_, Or.inr rfl, by rw [min_eq_right hl]; omega⟩
      obtain ⟨W, hW, hWm⟩ := key
      have hWagree : ∀ z, z ≠ e.1.1 → z ≠ e.1.2 → (z ∈ W ↔ z ∈ V) := by
        intro z h1 h2; rcases hW with rfl | rfl <;> simp [h1, h2]
      have hWe : (e.1.1 ∈ W ↔ e.1.2 ∈ W) := by
        rcases hW with rfl | rfl <;> simp
      obtain ⟨V', hV', hle⟩ := ih hL' W
      have hcc : confCount L W = confCount L V := by
        unfold confCount
        congr 1
        apply List.filter_congr
        intro e' he'
        have hd' := hd e' he'
        have c1 : e'.1.1 ∈ W ↔ e'.1.1 ∈ V := hWagree _ (Ne.symm hd'.1) (Ne.symm hd'.2.2.1)
        have c2 : e'.1.2 ∈ W ↔ e'.1.2 ∈ V := hWagree _ (Ne.symm hd'.2.1) (Ne.symm hd'.2.2.2)
        simp only [decide_eq_decide]
        exact isConflict_congr c1 c2
      have hcons : confCount (e :: L) V = confCount L V + 1 := by
        simp [confCount, h]
      refine ⟨V', ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        have hzL : ∀ e' ∈ L, z ≠ e'.1.1 ∧ z ≠ e'.1.2 := fun e' he' => hz e' (List.mem_cons_of_mem _ he')
        have hze := hz e List.mem_cons_self
        rw [hV'.1 z hzL]; exact hWagree z hze.1 hze.2
      · intro e' he'
        rcases List.mem_cons.1 he' with he'e | he'
        · rw [he'e]
          refine ⟨?_, fun hn => absurd h hn⟩
          have h1 : e.1.1 ∈ V' ↔ e.1.1 ∈ W :=
            hV'.1 _ (fun x hx => ⟨(hd x hx).1, (hd x hx).2.1⟩)
          have h2 : e.1.2 ∈ V' ↔ e.1.2 ∈ W :=
            hV'.1 _ (fun x hx => ⟨(hd x hx).2.2.1, (hd x hx).2.2.2⟩)
          rw [h1, h2]; exact hWe
        · obtain ⟨c1, c2⟩ := hV'.2 e' he'
          refine ⟨c1, fun hn => ?_⟩
          have hd' := hd e' he'
          have d1 : e'.1.1 ∈ W ↔ e'.1.1 ∈ V := hWagree _ (Ne.symm hd'.1) (Ne.symm hd'.2.2.1)
          have d2 : e'.1.2 ∈ W ↔ e'.1.2 ∈ V := hWagree _ (Ne.symm hd'.2.1) (Ne.symm hd'.2.2.2)
          have hn' : ¬ IsConflict W e' := fun hc => hn ((isConflict_congr d1 d2).1 hc)
          exact (c2 hn').trans d1
      · rw [hcons, ← hcc]
        omega
    · have hmc : minConf ((e :: L) ++ B) V = minConf (L ++ B) V := by
        simp [minConf, h]
      obtain ⟨V', hV', hle⟩ := ih hL' V
      have hcons : confCount (e :: L) V = confCount L V := by
        simp [confCount, h]
      have heV : e.1.1 ∈ V ↔ e.1.2 ∈ V := by
        by_contra hc; exact h ((isConflict_iff V e).2 hc)
      refine ⟨V', ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        have hzL : ∀ e' ∈ L, z ≠ e'.1.1 ∧ z ≠ e'.1.2 := fun e' he' => hz e' (List.mem_cons_of_mem _ he')
        exact hV'.1 z hzL
      · intro e' he'
        rcases List.mem_cons.1 he' with he'e | he'
        · rw [he'e]
          have h1 : e.1.1 ∈ V' ↔ e.1.1 ∈ V :=
            hV'.1 _ (fun x hx => ⟨(hd x hx).1, (hd x hx).2.1⟩)
          have h2 : e.1.2 ∈ V' ↔ e.1.2 ∈ V :=
            hV'.1 _ (fun x hx => ⟨(hd x hx).2.2.1, (hd x hx).2.2.2⟩)
          exact ⟨by rw [h1, h2]; exact heV, fun _ => h1⟩
        · exact hV'.2 e' he'
      · rw [hcons, hmc]; exact hle

end Layer

/-! ### Bits -/

section Bits

variable {d : ℕ}

theorem add_pow_eq_or (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ||| 2 ^ i := by
  have hr : x % 2 ^ (i + 1) < 2 ^ i := by
    rw [Nat.mod_pow_succ]
    have h0 : x / 2 ^ i % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
      rcases this with h1 | h1
      · exact h1
      · simp [h1] at h
    rw [h0]; simpa using Nat.mod_lt x (Nat.two_pow_pos i)
  have hr' : x % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx : x = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| x % 2 ^ (i + 1) := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr']
    exact (Nat.div_add_mod x (2 ^ (i + 1))).symm
  have hlt : x % 2 ^ (i + 1) + 2 ^ i < 2 ^ (i + 1) := by
    have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    generalize x % 2 ^ (i + 1) = r at hr ⊢
    omega
  have hsum : x + 2 ^ i = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) ||| (x % 2 ^ (i + 1) ||| 2 ^ i) := by
    rw [Nat.or_two_pow_eq_add_of_lt hr, ← Nat.two_pow_add_eq_or_of_lt hlt]
    have := Nat.div_add_mod x (2 ^ (i + 1))
    omega
  rw [hsum]
  conv_rhs => rw [hx]
  rw [Nat.or_assoc]

theorem add_pow_eq_xor (x i : ℕ) (h : x.testBit i = false) : x + 2 ^ i = x ^^^ 2 ^ i := by
  rw [add_pow_eq_or x i h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hj : i = j
  · subst hj; simp [h]
  · simp [hj]

/-- Flip bit `i`. -/
def flp (d i : ℕ) (x : Fin (2 ^ d)) : Fin (2 ^ d) :=
  if h : x.val ^^^ 2 ^ i < 2 ^ d then ⟨x.val ^^^ 2 ^ i, h⟩ else x

theorem flp_val {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : (flp d i x).val = x.val ^^^ 2 ^ i := by
  have : x.val ^^^ 2 ^ i < 2 ^ d := Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by norm_num) hi)
  simp [flp, this]

theorem testBit_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) (j : ℕ) :
    (flp d i x).val.testBit j = if j = i then !x.val.testBit i else x.val.testBit j := by
  rw [flp_val hi, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j = i
  · subst hj; simp
  · have : ¬ (i = j) := fun h => hj h.symm
    simp [hj, this]

theorem fin_ext_bits {x y : Fin (2 ^ d)} (h : ∀ j, x.val.testBit j = y.val.testBit j) : x = y :=
  Fin.ext (Nat.eq_of_testBit_eq h)

theorem flp_flp {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : flp d i (flp d i x) = x :=
  fin_ext_bits fun j => by
    simp only [testBit_flp hi]
    by_cases hj : j = i <;> simp [hj]

theorem flp_bit_self {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) :
    (flp d i x).val.testBit i = !x.val.testBit i := by
  simp [testBit_flp hi]

theorem flp_bit_ne {i j : ℕ} (hi : i < d) (x : Fin (2 ^ d)) (hj : j ≠ i) :
    (flp d i x).val.testBit j = x.val.testBit j := by
  simp [testBit_flp hi, hj]

theorem flp_ne {i : ℕ} (hi : i < d) (x : Fin (2 ^ d)) : x ≠ flp d i x := by
  intro h
  have := flp_bit_self hi x
  rw [← h] at this
  cases hb : x.val.testBit i <;> simp [hb] at this

end Bits

/-! ### Layers of the hypercube -/

section Cube

variable {d : ℕ}

/-- The layer `L` consists of the gates `(x, x ⊕ 2^i)`, one for each `x` with bit `i` clear. -/
def LayerSpec (d i : ℕ) (L : List (Edge (2 ^ d))) : Prop :=
  L.Nodup ∧ (∀ e ∈ L, e.1.1.val.testBit i = false ∧ e.1.2 = flp d i e.1.1) ∧
    ∀ x : Fin (2 ^ d), x.val.testBit i = false → ∃ e ∈ L, e.1.1 = x

theorem hcLayer_mem {i : ℕ} (hi : i < d) (e : Edge (2 ^ d)) :
    e ∈ hcLayer d i ↔ e.1.1.val.testBit i = false ∧ e.1.2 = flp d i e.1.1 := by
  unfold hcLayer
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, -, hx⟩
    split at hx
    · rename_i h
      have hx' := Option.some.inj hx
      subst hx'
      refine ⟨by simpa using h.1, ?_⟩
      apply Fin.ext
      rw [flp_val hi]
      exact add_pow_eq_xor _ _ (by simpa using h.1)
    · exact absurd hx (by simp)
  · rintro ⟨h1, h2⟩
    have hv : e.1.2.val = e.1.1.val + 2 ^ i := by
      rw [h2, flp_val hi, ← add_pow_eq_xor _ _ h1]
    have hlt : e.1.1.val + 2 ^ i < 2 ^ d := by rw [← hv]; exact e.1.2.2
    refine ⟨e.1.1, List.mem_finRange _, ?_⟩
    split
    · congr 1
      apply Subtype.ext
      exact Prod.ext rfl (Fin.ext hv.symm)
    · rename_i hc
      exact absurd ⟨by simpa using h1, hlt⟩ hc

theorem hcLayer_spec {i : ℕ} (hi : i < d) : LayerSpec d i (hcLayer d i) := by
  refine ⟨?_, fun e he => (hcLayer_mem hi e).1 he, ?_⟩
  · unfold hcLayer
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro x x' b hb hb'
    split at hb
    · split at hb'
      · have e1 := Option.some.inj hb
        have e2 := Option.some.inj hb'
        have h3 := congrArg (fun e : Edge (2 ^ d) => e.1.1) (e1.trans e2.symm)
        simp at h3
        exact h3
      · exact absurd hb' (by simp)
    · exact absurd hb (by simp)
  · intro x hx
    have hne : x ≠ flp d i x := flp_ne hi x
    refine ⟨⟨(x, flp d i x), hne⟩, ?_, rfl⟩
    rw [hcLayer_mem hi]
    exact ⟨hx, rfl⟩

theorem LayerSpec.reverse {i : ℕ} {L : List (Edge (2 ^ d))} (h : LayerSpec d i L) :
    LayerSpec d i L.reverse := by
  refine ⟨List.nodup_reverse.2 h.1, fun e he => h.2.1 e (List.mem_reverse.1 he), fun x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := h.2.2 x hx
  exact ⟨e, List.mem_reverse.2 he, hex⟩

theorem LayerSpec.pairwise {i : ℕ} (hi : i < d) {L : List (Edge (2 ^ d))} (h : LayerSpec d i L) :
    L.Pairwise GDisj := by
  have hnd : L.Pairwise (· ≠ ·) := h.1
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro e e' he he' hne
  obtain ⟨b1, p1⟩ := h.2.1 e he
  obtain ⟨b2, p2⟩ := h.2.1 e' he'
  have haa : e.1.1 ≠ e'.1.1 := by
    intro hh
    apply hne
    apply Subtype.ext
    apply Prod.ext hh
    rw [p1, p2, hh]
  have hb1 : (e.1.2).val.testBit i = true := by
    rw [p1, flp_bit_self hi, b1]; rfl
  have hb2 : (e'.1.2).val.testBit i = true := by
    rw [p2, flp_bit_self hi, b2]; rfl
  refine ⟨haa, ?_, ?_, ?_⟩
  · intro hh; rw [hh] at b1; rw [b1] at hb2; exact absurd hb2 (by simp)
  · intro hh; rw [← hh] at b2; rw [b2] at hb1; exact absurd hb1 (by simp)
  · intro hh
    apply haa
    rw [p1, p2] at hh
    have h3 := congrArg (flp d i) hh
    rwa [flp_flp hi, flp_flp hi] at h3

end Cube

/-! ### The potential -/

section Potential

variable {d : ℕ}

open Classical in
/-- The base points of the fibres of the subcube spanned by the dimensions `l`: sites with all bits of `l` clear. -/
def Bs (d : ℕ) (l : List ℕ) : Finset (Fin (2 ^ d)) :=
  univ.filter fun z => ∀ j ∈ l, z.val.testBit j = false

open Classical in
/-- The fibre of the subcube spanned by `l` through `b`: the sites agreeing with `b` outside `l`. -/
def fib (d : ℕ) (l : List ℕ) (b : Fin (2 ^ d)) : Finset (Fin (2 ^ d)) :=
  univ.filter fun y => ∀ j, j ∉ l → y.val.testBit j = b.val.testBit j

/-- `min(a, s − a)`. -/
def gg (a s : ℕ) : ℕ := min a (s - a)

/-- The potential: the sum over fibres `F` of `min(|V ∩ F|, |F| − |V ∩ F|)`. -/
def Phi (d : ℕ) (l : List ℕ) (V : Finset (Fin (2 ^ d))) : ℕ :=
  ∑ b ∈ Bs d l, gg (V ∩ fib d l b).card (fib d l b).card

theorem mem_Bs {l : List ℕ} {z : Fin (2 ^ d)} : z ∈ Bs d l ↔ ∀ j ∈ l, z.val.testBit j = false := by
  simp [Bs]

theorem mem_fib {l : List ℕ} {b y : Fin (2 ^ d)} :
    y ∈ fib d l b ↔ ∀ j, j ∉ l → y.val.testBit j = b.val.testBit j := by
  simp [fib]

variable {i : ℕ} {l' : List ℕ}

theorem fib_cons (hi : i < d) {b : Fin (2 ^ d)} (hb : b ∈ Bs d (i :: l')) :
    fib d (i :: l') b = fib d l' b ∪ fib d l' (flp d i b) := by
  have hbi : b.val.testBit i = false := mem_Bs.1 hb i List.mem_cons_self
  ext y
  simp only [mem_fib, Finset.mem_union, List.mem_cons, not_or]
  constructor
  · intro h
    by_cases hy : y.val.testBit i = false
    · left
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hy, hbi]
      · exact h j ⟨hji, hj⟩
    · right
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [flp_bit_self hi, hbi]
        simpa using hy
      · rw [flp_bit_ne hi _ hji]; exact h j ⟨hji, hj⟩
  · rintro (h | h) j ⟨hji, hj⟩
    · exact h j hj
    · rw [h j hj, flp_bit_ne hi _ hji]

theorem fib_disj (hi : i < d) (hil : i ∉ l') {b : Fin (2 ^ d)} (hb : b ∈ Bs d (i :: l')) :
    Disjoint (fib d l' b) (fib d l' (flp d i b)) := by
  have hbi : b.val.testBit i = false := mem_Bs.1 hb i List.mem_cons_self
  rw [Finset.disjoint_left]
  intro y h1 h2
  have e1 := mem_fib.1 h1 i hil
  have e2 := mem_fib.1 h2 i hil
  rw [flp_bit_self hi, hbi] at e2
  rw [hbi] at e1
  rw [e1] at e2
  simp at e2

theorem flp_mem_fib (hi : i < d) (hil : i ∉ l') {b y : Fin (2 ^ d)} :
    flp d i y ∈ fib d l' (flp d i b) ↔ y ∈ fib d l' b := by
  simp only [mem_fib]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  by_cases hj : j = i
  · subst hj; simp [flp_bit_self hi]
  · simp [flp_bit_ne hi _ hj]

theorem mem_fib_flp (hi : i < d) (hil : i ∉ l') {b y : Fin (2 ^ d)} (hy : y ∈ fib d l' (flp d i b)) :
    flp d i y ∈ fib d l' b := by
  rw [← flp_mem_fib hi hil (b := b), flp_flp hi]
  exact hy

theorem card_fib_flp (hi : i < d) (hil : i ∉ l') (b : Fin (2 ^ d)) :
    (fib d l' (flp d i b)).card = (fib d l' b).card := by
  symm
  apply Finset.card_nbij' (flp d i) (flp d i)
  · intro y hy; exact (flp_mem_fib hi hil).2 hy
  · intro y hy; exact mem_fib_flp hi hil hy
  · intro y _; exact flp_flp hi y
  · intro y _; exact flp_flp hi y

theorem sum_split (hi : i < d) (hil : i ∉ l') (h : Fin (2 ^ d) → ℕ) :
    ∑ b ∈ Bs d (i :: l'), (h b + h (flp d i b)) = ∑ b ∈ Bs d l', h b := by
  classical
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (Bs d l') (fun z : Fin (2 ^ d) => z.val.testBit i = false) h]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_Bs, Finset.mem_filter, List.mem_cons]
    constructor
    · intro hz; exact ⟨fun j hj => hz j (Or.inr hj), hz i (Or.inl rfl)⟩
    · rintro ⟨hz, hzi⟩ j (rfl | hj)
      · exact hzi
      · exact hz j hj
  · apply Finset.sum_nbij' (flp d i) (flp d i)
    · intro b hb
      have hb' := mem_Bs.1 hb
      simp only [Finset.mem_filter, mem_Bs]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hji : j ≠ i := fun e => hil (e ▸ hj)
        rw [flp_bit_ne hi _ hji]; exact hb' j (List.mem_cons_of_mem _ hj)
      · rw [flp_bit_self hi, hb' i List.mem_cons_self]; simp
    · intro b hb
      simp only [Finset.mem_filter, mem_Bs] at hb
      obtain ⟨hb1, hb2⟩ := hb
      rw [mem_Bs]
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [flp_bit_self hi]; simpa using hb2
      · have hji : j ≠ i := fun e => hil (e ▸ hj)
        rw [flp_bit_ne hi _ hji]; exact hb1 j hj
    · intro b _; exact flp_flp hi b
    · intro b _; exact flp_flp hi b
    · intro b _; rfl

/-- The one-fibre inequality: peeling a layer in dimension `i`. -/
theorem step_base (hi : i < d) (hil : i ∉ l') (V V' : Finset (Fin (2 ^ d)))
    (h1 : ∀ x : Fin (2 ^ d), x.val.testBit i = false → (x ∈ V' ↔ flp d i x ∈ V'))
    (h2 : ∀ x : Fin (2 ^ d), x.val.testBit i = false → (x ∈ V ↔ flp d i x ∈ V) → (x ∈ V' ↔ x ∈ V))
    (b : Fin (2 ^ d)) (hb : b ∈ Bs d (i :: l')) :
    gg (V ∩ fib d (i :: l') b).card (fib d (i :: l') b).card ≤
      ((fib d l' b).filter fun x => ¬ (x ∈ V ↔ flp d i x ∈ V)).card +
      gg (V' ∩ fib d l' b).card (fib d l' b).card +
      gg (V' ∩ fib d l' (flp d i b)).card (fib d l' (flp d i b)).card := by
  classical
  have hbi : b.val.testBit i = false := mem_Bs.1 hb i List.mem_cons_self
  set F0 := fib d l' b with hF0
  set F1 := fib d l' (flp d i b) with hF1
  have hF0bit : ∀ x ∈ F0, x.val.testBit i = false := by
    intro x hx; rw [mem_fib.1 hx i hil, hbi]
  have hdisj := fib_disj hi hil hb
  have hFeq : fib d (i :: l') b = F0 ∪ F1 := fib_cons hi hb
  have hF1card : F1.card = F0.card := card_fib_flp hi hil b
  set A0 := F0.filter (fun x => x ∈ V) with hA0
  set A1 := F0.filter (fun x => flp d i x ∈ V) with hA1
  set B := F0.filter (fun x => x ∈ V') with hB
  set C := F0.filter (fun x => ¬ (x ∈ V ↔ flp d i x ∈ V)) with hC
  have f1 : (V ∩ F0).card = A0.card := by
    congr 1; ext x; simp [hA0, and_comm]
  have f2 : (V ∩ F1).card = A1.card := by
    symm
    apply Finset.card_nbij' (flp d i) (flp d i)
    · intro x hx
      simp only [hA1, Finset.mem_coe, Finset.mem_filter] at hx
      simp only [Finset.mem_coe, Finset.mem_inter]
      exact ⟨hx.2, (flp_mem_fib hi hil).2 hx.1⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_inter] at hy
      simp only [hA1, Finset.mem_coe, Finset.mem_filter]
      refine ⟨mem_fib_flp hi hil hy.2, ?_⟩
      rw [flp_flp hi]; exact hy.1
    · intro x _; exact flp_flp hi x
    · intro x _; exact flp_flp hi x
  have f3 : (V ∩ fib d (i :: l') b).card = (V ∩ F0).card + (V ∩ F1).card := by
    rw [hFeq, Finset.inter_union_distrib_left]
    apply Finset.card_union_of_disjoint
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
  have f4 : (fib d (i :: l') b).card = F0.card + F1.card := by
    rw [hFeq]; exact Finset.card_union_of_disjoint hdisj
  have f5 : (V' ∩ F0).card = B.card := by
    congr 1; ext x; simp [hB, and_comm]
  have f6 : (V' ∩ F1).card = B.card := by
    symm
    apply Finset.card_nbij' (flp d i) (flp d i)
    · intro x hx
      simp only [hB, Finset.mem_coe, Finset.mem_filter] at hx
      simp only [Finset.mem_coe, Finset.mem_inter]
      exact ⟨(h1 x (hF0bit x hx.1)).1 hx.2, (flp_mem_fib hi hil).2 hx.1⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_inter] at hy
      have hy0 := mem_fib_flp hi hil hy.2
      simp only [hB, Finset.mem_coe, Finset.mem_filter]
      refine ⟨hy0, ?_⟩
      have := (h1 _ (hF0bit _ hy0)).2
      rw [flp_flp hi] at this
      exact this hy.1
    · intro x _; exact flp_flp hi x
    · intro x _; exact flp_flp hi x
  have hCeq : C = (A0 ∪ A1) \ (A0 ∩ A1) := by
    ext x; simp only [hC, hA0, hA1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have hsub : A0 ∩ A1 ⊆ A0 ∪ A1 := fun x hx => Finset.mem_union_left _ (Finset.mem_inter.1 hx).1
  have f7 : C.card + (A0 ∩ A1).card = (A0 ∪ A1).card := by
    rw [hCeq]; exact Finset.card_sdiff_add_card_eq_card hsub
  have f8 : (A0 ∪ A1).card + (A0 ∩ A1).card = A0.card + A1.card := Finset.card_union_add_card_inter _ _
  have hlo : A0 ∩ A1 ⊆ B := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := Finset.mem_inter.1 hx
    simp only [hA0, hA1, Finset.mem_filter] at hx0 hx1
    simp only [hB, Finset.mem_filter]
    exact ⟨hx0.1, (h2 x (hF0bit x hx0.1) ⟨fun _ => hx1.2, fun _ => hx0.2⟩).2 hx0.2⟩
  have hhi : B ⊆ A0 ∪ A1 := by
    intro x hx
    simp only [hB, Finset.mem_filter] at hx
    simp only [hA0, hA1, Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    simp only [not_or, not_and] at hcon
    have hxV : x ∉ V := fun h => (hcon.1 hx.1) h
    have hfV : flp d i x ∉ V := fun h => (hcon.2 hx.1) h
    have := (h2 x (hF0bit x hx.1) ⟨fun h => absurd h hxV, fun h => absurd h hfV⟩).1 hx.2
    exact hxV this
  have hc1 : (A0 ∩ A1).card ≤ B.card := Finset.card_le_card hlo
  have hc2 : B.card ≤ (A0 ∪ A1).card := Finset.card_le_card hhi
  have hc3 : (A0 ∪ A1).card ≤ F0.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [f3, f4, f1, f2, f5, f6, hF1card]
  unfold gg
  omega

theorem sum_cb_le (hil : i ∉ l') (L : List (Edge (2 ^ d))) (hL : LayerSpec d i L)
    (V : Finset (Fin (2 ^ d))) :
    ∑ b ∈ Bs d (i :: l'), ((fib d l' b).filter fun x => ¬ (x ∈ V ↔ flp d i x ∈ V)).card ≤ confCount L V := by
  classical
  rw [← Finset.card_biUnion]
  · have hsub : (Bs d (i :: l')).biUnion (fun b => (fib d l' b).filter fun x => ¬ (x ∈ V ↔ flp d i x ∈ V)) ⊆
        ((L.filter fun e => decide (IsConflict V e)).toFinset).image (fun e => e.1.1) := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hxF, hxc⟩ := Finset.mem_filter.1 hxb
      have hbi : b.val.testBit i = false := mem_Bs.1 hb i List.mem_cons_self
      have hxi : x.val.testBit i = false := by rw [mem_fib.1 hxF i hil, hbi]
      obtain ⟨e, he, hex⟩ := hL.2.2 x hxi
      refine Finset.mem_image.2 ⟨e, ?_, hex⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨he, ?_⟩
      rw [decide_eq_true_iff, isConflict_iff, (hL.2.1 e he).2, hex]
      exact hxc
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ ≤ _ := List.toFinset_card_le _
  · intro b hb b' hb' hne
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have e1 := mem_fib.1 (Finset.mem_filter.1 hx).1
    have e2 := mem_fib.1 (Finset.mem_filter.1 hx').1
    apply hne
    apply fin_ext_bits
    intro j
    by_cases hj : j ∈ l'
    · rw [mem_Bs.1 hb j (List.mem_cons_of_mem _ hj), mem_Bs.1 hb' j (List.mem_cons_of_mem _ hj)]
    · rw [← e1 j hj, ← e2 j hj]

theorem phi_le_minConf (l : List ℕ) :
    ∀ (g : ℕ → List (Edge (2 ^ d))), l.Nodup → (∀ i ∈ l, i < d ∧ LayerSpec d i (g i)) →
      ∀ V : Finset (Fin (2 ^ d)), Phi d l V ≤ minConf (l.map g).flatten V := by
  induction l with
  | nil =>
    intro g _ _ V
    simp only [Phi, List.map_nil, List.flatten_nil, minConf, Nat.le_zero]
    apply Finset.sum_eq_zero
    intro b _
    have hcard : (fib d [] b).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y hy y' hy'
      apply fin_ext_bits
      intro j
      rw [mem_fib.1 hy j (List.not_mem_nil), mem_fib.1 hy' j (List.not_mem_nil)]
    have : (V ∩ fib d [] b).card ≤ (fib d [] b).card := Finset.card_le_card Finset.inter_subset_right
    unfold gg; omega
  | cons i l' ih =>
    intro g hnd hg V
    rw [List.nodup_cons] at hnd
    obtain ⟨hil, hnd'⟩ := hnd
    obtain ⟨hi, hspec⟩ := hg i List.mem_cons_self
    have hg' : ∀ j ∈ l', j < d ∧ LayerSpec d j (g j) := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.flatten_cons]
    obtain ⟨V', hV', hle⟩ := layer_aux (g i) (LayerSpec.pairwise hi hspec) (l'.map g).flatten V
    have ih' := ih g hnd' hg' V'
    have h1 : ∀ x : Fin (2 ^ d), x.val.testBit i = false → (x ∈ V' ↔ flp d i x ∈ V') := by
      intro x hx
      obtain ⟨e, he, hex⟩ := hspec.2.2 x hx
      have := (hV'.2 e he).1
      rw [(hspec.2.1 e he).2, hex] at this
      exact this
    have h2 : ∀ x : Fin (2 ^ d), x.val.testBit i = false →
        (x ∈ V ↔ flp d i x ∈ V) → (x ∈ V' ↔ x ∈ V) := by
      intro x hx hxx
      obtain ⟨e, he, hex⟩ := hspec.2.2 x hx
      have hnc : ¬ IsConflict V e := fun hc =>
        (isConflict_iff V e).1 hc (by rw [(hspec.2.1 e he).2, hex]; exact hxx)
      have := (hV'.2 e he).2 hnc
      rw [hex] at this
      exact this
    let T : Fin (2 ^ d) → ℕ := fun b => gg (V' ∩ fib d l' b).card (fib d l' b).card
    have hsum := sum_split hi hil T
    have hcb := sum_cb_le (l' := l') hil (g i) hspec V
    have hP : Phi d (i :: l') V ≤ ∑ b ∈ Bs d (i :: l'),
        (((fib d l' b).filter fun x => ¬ (x ∈ V ↔ flp d i x ∈ V)).card + (T b + T (flp d i b))) :=
      Finset.sum_le_sum fun b hb => by
        have := step_base hi hil V V' h1 h2 b hb
        simp only [T]; omega
    rw [Finset.sum_add_distrib] at hP
    have hPhi' : Phi d l' V' = ∑ b ∈ Bs d l', T b := rfl
    omega

theorem phi_full (l : List ℕ) (hc : ∀ j < d, j ∈ l) (V : Finset (Fin (2 ^ d))) :
    Phi d l V = gg V.card (2 ^ d) := by
  have hbit : ∀ z : Fin (2 ^ d), ∀ j, d ≤ j → z.val.testBit j = false := fun z j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le z.2 (Nat.pow_le_pow_right (by norm_num) hj))
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  let z0 : Fin (2 ^ d) := ⟨0, hpos⟩
  have hBs : Bs d l = {z0} := by
    ext z
    rw [mem_Bs, Finset.mem_singleton]
    constructor
    · intro h
      apply fin_ext_bits
      intro j
      by_cases hj : j < d
      · rw [h j (hc j hj)]; simp [z0]
      · rw [hbit z j (by omega)]; simp [z0]
    · rintro rfl j _; simp [z0]
  have hfib : fib d l z0 = Finset.univ := by
    ext y
    simp only [mem_fib, Finset.mem_univ, iff_true]
    intro j hj
    have : d ≤ j := by
      by_contra h; exact hj (hc j (by omega))
    rw [hbit y j this]; simp [z0]
  unfold Phi
  rw [hBs, Finset.sum_singleton, hfib]
  simp

end Potential

/-! ### The theorem -/

theorem hcBlock_eq (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    hcBlock d σ = ((List.ofFn fun j : Fin d => (σ j).val).map (hcLayer d)).flatten := by
  unfold hcBlock
  rw [List.map_ofFn]; rfl

theorem minConf_hypercube (d : ℕ) (l : List ℕ) (g : ℕ → List (Edge (2 ^ d))) (hnd : l.Nodup)
    (hl : ∀ i ∈ l, i < d ∧ LayerSpec d i (g i)) (hc : ∀ j < d, j ∈ l) (A : Finset (Fin (2 ^ d))) :
    min A.card (2 ^ d - A.card) ≤ minConf (l.map g).flatten A := by
  have := phi_le_minConf l g hnd hl A
  rwa [phi_full l hc A] at this

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
theorem hypercubeWall : HypercubeWall := by
  intro d σ A
  set l : List ℕ := List.ofFn fun j : Fin d => (σ j).val with hl
  have hnd : l.Nodup := by
    rw [hl, List.nodup_ofFn]
    intro a b hab
    exact σ.injective (Fin.ext hab)
  have hmem : ∀ i, i ∈ l ↔ i < d := by
    intro i
    rw [hl, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩; exact (σ j).2
    · intro hi
      exact ⟨σ.symm ⟨i, hi⟩, by simp⟩
  have hc : ∀ j < d, j ∈ l := fun j hj => (hmem j).2 hj
  have hlt : ∀ i ∈ l, i < d := fun i hi => (hmem i).1 hi
  unfold wallCost
  apply le_min
  · rw [hcBlock_eq]
    exact minConf_hypercube d l (hcLayer d) hnd (fun i hi => ⟨hlt i hi, hcLayer_spec (hlt i hi)⟩) hc A
  · have e : (hcBlock d σ).reverse =
        (l.reverse.map (fun i => (hcLayer d i).reverse)).flatten := by
      rw [hcBlock_eq, List.reverse_flatten, List.map_map, List.map_reverse]; rfl
    rw [e]
    exact minConf_hypercube d l.reverse (fun i => (hcLayer d i).reverse) (List.nodup_reverse.2 hnd)
      (fun i hi => ⟨hlt i (List.mem_reverse.1 hi), (hcLayer_spec (hlt i (List.mem_reverse.1 hi))).reverse⟩)
      (fun j hj => List.mem_reverse.2 (hc j hj)) A

end Hypercube

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
theorem hypercubeWall : HypercubeWall := Hypercube.hypercubeWall

end StrongDesign
