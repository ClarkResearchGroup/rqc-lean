import PathGap.Qubit.PairRelations
import RqcLean.Matrix.Positive.IntegerCertificate

/-!
# Counting pairs of labels site by site

The finite data of `PathGap.Qubit.PairCertificate` consist of numbers of pairs `(R, S)` of labels with prescribed
symplectic products, equalities and block words. A pair is a function from the sites to `4 × 4` local values, and each
of these properties is determined by finitely many bits, each of which is either the parity or the disjunction over the
sites of a bit of the local value. This file contains an algorithm that computes the distribution of such a vector of
bits by adding the sites one after the other, and the proof that its result is the number of pairs. The algorithm uses
only binary natural numbers, so that the kernel evaluates it quickly; it is written with recursors for the same reason.
The last part turns raw data that pass Boolean checks, which the kernel evaluates, into an inhabitant of
`PairCertificate`; numbers in `ℤ[√5]` are compared with `0` at two rational bounds of `√5`.

## Main definitions

* `Test`: a bit that is the parity or the disjunction over the sites of a local bit; `state T n i η`: the bits of `η`;
* `dist`, `total`: the distribution of the bits, and the sum of `2 ^ φ (state)` over all pairs;
* `countP`, `countC`, `countN`: the counts of pairs in given relations and classes, as the digits of one number;
* `LayerRaw`, `Raw`: raw data of a pair certificate (natural numbers, integers and elements of `ℤ[√5]`), with Boolean
  checks such as `Raw.avgOk`, `Raw.yOk`, `Raw.quadOk` and the checks against the counts `Raw.pcheck`, `Raw.Ccheck`,
  `LayerRaw.wcheck`.

## Main results

* `total_eq_sum`: `total T n φ = ∑ η, 2 ^ φ (state T (n + 1) 0 η)`;
* `card_digit`: the number of elements with `f = j` is the digit `j` of `∑ x, B ^ f x` in base `B`;
* `card_pairs`: a number of pairs whose property is read off from the bits is a digit of `total`;
* `card_rel_rel`, `card_class`, `card_rel_class`: the three kinds of counts in `PairCertificate` are digits of
  `countP`, `countC` and `countN`;
* `form_nonneg`: a quadratic form with coefficients in `ℤ[√5]` is nonnegative if it is nonnegative at two rational
  bounds of `√5`, which is checked with `Rqc.QuadCert`;
* `Raw.cert`: raw data that pass all checks define a `PairCertificate`.
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.PairCount

/-! ## Evaluation -/

/-- `k x`, with `x` evaluated to a numeral first. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k (nat_lit 0)) (fun m _ => k (Nat.succ m)) x

/-- `k l`, with all entries of `l` evaluated first. -/
def forceList {α : Type} (l : List (ℕ × ℕ)) : (List (ℕ × ℕ) → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => force x.1 fun a => force x.2 fun b => ih fun l' => k ((a, b) :: l')) l

@[simp] lemma force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

@[simp] lemma forceList_eq {α : Type} (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    change force x.1 (fun a => force x.2 fun b => forceList l fun l' => k ((a, b) :: l')) = _
    rw [force_eq, force_eq, ih]

/-- Finite distributions on `ℕ`, stored as binary trees. A leaf holds a key and its weight; a node holds a power of two,
and a key goes to the left if this bit of the key is zero. -/
inductive Tree
  | nil
  | leaf (k c : ℕ)
  | node (m : ℕ) (l r : Tree)

/-- Add the weight `c` at the key `k`. -/
def Tree.ins (k c : ℕ) (t : Tree) : Tree :=
  Tree.rec (.leaf k c)
    (fun k' c' => Bool.rec
      (force (Nat.pow 2 (Nat.log2 (Nat.xor k k'))) fun m =>
        Bool.rec (.node m (.leaf k' c') (.leaf k c)) (.node m (.leaf k c) (.leaf k' c')) (Nat.beq (Nat.land k m) 0))
      (force (Nat.add c' c) fun c => .leaf k' c) (Nat.beq k k'))
    (fun m l r il ir => Bool.rec (.node m l ir) (.node m il r) (Nat.beq (Nat.land k m) 0)) t

/-- The list of the keys with their weights, followed by a given list. -/
def Tree.toList (t : Tree) : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  Tree.rec (fun a => a) (fun k c a => (k, c) :: a) (fun _ _ _ il ir a => il (ir a)) t

/-- The sum of `φ` against the distribution. -/
def Tree.mass (φ : ℕ → ℕ) : Tree → ℕ
  | .nil => 0
  | .leaf k c => c * φ k
  | .node _ l r => l.mass φ + r.mass φ

/-- The sum of `φ` against a distribution given as a list. -/
def listMass (φ : ℕ → ℕ) (l : List (ℕ × ℕ)) : ℕ := (l.map fun x => x.2 * φ x.1).sum

@[simp] lemma listMass_nil (φ : ℕ → ℕ) : listMass φ [] = 0 := rfl

@[simp] lemma listMass_cons (φ : ℕ → ℕ) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    listMass φ (x :: l) = x.2 * φ x.1 + listMass φ l := by
  simp [listMass]

lemma Tree.mass_ins (φ : ℕ → ℕ) (k c : ℕ) (t : Tree) : (t.ins k c).mass φ = c * φ k + t.mass φ := by
  induction t with
  | nil => rfl
  | leaf k' c' =>
    change Tree.mass φ (Bool.rec (force (Nat.pow 2 (Nat.log2 (Nat.xor k k'))) fun m => Bool.rec
      (Tree.node m (.leaf k' c') (.leaf k c)) (Tree.node m (.leaf k c) (.leaf k' c')) (Nat.beq (Nat.land k m) 0))
      (force (Nat.add c' c) fun c => Tree.leaf k' c) (Nat.beq k k')) = _
    rw [force_eq, force_eq]
    cases h : Nat.beq k k' with
    | false =>
      generalize Nat.pow 2 (Nat.log2 (Nat.xor k k')) = m
      change Tree.mass φ (Bool.rec (Tree.node m (.leaf k' c') (.leaf k c)) (Tree.node m (.leaf k c) (.leaf k' c'))
        (Nat.beq (Nat.land k m) 0)) = _
      cases Nat.beq (Nat.land k m) 0 <;> simp [Tree.mass, add_comm]
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h
      change (c' + c) * φ k = c * φ k + c' * φ k
      ring
  | node m l r il ir =>
    change Tree.mass φ (Bool.rec (Tree.node m l (r.ins k c)) (Tree.node m (l.ins k c) r) (Nat.beq (Nat.land k m) 0)) = _
    cases Nat.beq (Nat.land k m) 0
    · change l.mass φ + (r.ins k c).mass φ = _ + (l.mass φ + r.mass φ)
      rw [ir]; ring
    · change (l.ins k c).mass φ + r.mass φ = _ + (l.mass φ + r.mass φ)
      rw [il]; ring

lemma Tree.mass_toList (φ : ℕ → ℕ) (t : Tree) (a : List (ℕ × ℕ)) :
    listMass φ (t.toList a) = t.mass φ + listMass φ a := by
  induction t generalizing a with
  | nil => exact (zero_add _).symm
  | leaf k c => exact listMass_cons _ _ _
  | node m l r il ir =>
    change listMass φ (l.toList (r.toList a)) = l.mass φ + r.mass φ + _
    rw [il, ir, add_assoc]

/-- The combination of two states: parity on the bits of the mask `mx`, disjunction on the bits of the mask `mo`. -/
def join (mx mo s t : ℕ) : ℕ := Nat.lor (Nat.land (Nat.xor s t) mx) (Nat.land (Nat.lor s t) mo)

/-- Add the distribution `l`, combined with the state `s` and multiplied by `c`. -/
def shift (mx mo s c : ℕ) (l : List (ℕ × ℕ)) : Tree → Tree :=
  List.rec (fun t => t) (fun x _ ih t => force (join mx mo s x.1) fun k => force (Nat.mul c x.2) fun c' =>
    ih (t.ins k c')) l

/-- The distribution of the combination of two independent states. -/
def conv (mx mo : ℕ) (B l : List (ℕ × ℕ)) : Tree → Tree :=
  List.rec (fun t => t) (fun x _ ih t => ih (shift mx mo x.1 x.2 B t)) l

/-- Collect equal keys. -/
def collect (l : List (ℕ × ℕ)) : Tree → Tree :=
  List.rec (fun t => t) (fun x _ ih t => force x.1 fun k => ih (t.ins k x.2)) l

lemma mass_shift (φ : ℕ → ℕ) (mx mo s c : ℕ) (l : List (ℕ × ℕ)) (t : Tree) :
    (shift mx mo s c l t).mass φ = c * listMass (fun x => φ (join mx mo s x)) l + t.mass φ := by
  induction l generalizing t with
  | nil => simp [shift]
  | cons x l ih =>
    change (force (join mx mo s x.1) fun k => force (Nat.mul c x.2) fun c' => shift mx mo s c l (t.ins k c')).mass φ = _
    rw [force_eq, force_eq, ih, Tree.mass_ins, listMass_cons]
    change _ + (c * x.2 * _ + _) = _
    ring

lemma mass_conv (φ : ℕ → ℕ) (mx mo : ℕ) (B l : List (ℕ × ℕ)) (t : Tree) :
    (conv mx mo B l t).mass φ = listMass (fun s => listMass (fun x => φ (join mx mo s x)) B) l + t.mass φ := by
  induction l generalizing t with
  | nil => simp [conv]
  | cons x l ih =>
    change (conv mx mo B l (shift mx mo x.1 x.2 B t)).mass φ = _
    rw [ih, mass_shift, listMass_cons]
    ring

lemma mass_collect (φ : ℕ → ℕ) (l : List (ℕ × ℕ)) (t : Tree) : (collect l t).mass φ = listMass φ l + t.mass φ := by
  induction l generalizing t with
  | nil => simp [collect]
  | cons x l ih =>
    change (force x.1 fun k => collect l (t.ins k x.2)).mass φ = _
    rw [force_eq, ih, Tree.mass_ins, listMass_cons]
    ring

/-! ## The bits of a pair -/

/-- The value of the first label of a pair on a site, and the value of the second one. -/
abbrev Site := (Bool × Bool) × (Bool × Bool)

/-- The list of all local values. -/
def sites : List Site :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
    [false, true].map fun d => ((a, b), (c, d))

lemma sum_sites (f : Site → ℕ) : (sites.map f).sum = ∑ x, f x := by
  simp only [sites, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, List.sum_cons, List.sum_nil, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- A bit of a pair of labels: the parity over the sites (`isXor = true`) or the disjunction over the sites
(`isXor = false`) of the bits `loc k x`, where `x` is the local value of the pair at the site `k`. -/
structure Test where
  /-- parity or disjunction -/
  isXor : Bool
  /-- the local bit -/
  loc : ℕ → Site → Bool

/-- The combination of two values of the bit `t`. -/
def Test.op (t : Test) (a b : Bool) : Bool := if t.isXor then xor a b else a || b

/-- The value of the bit on the sites `i, …, i + n - 1`. -/
def Test.val (t : Test) : (n i : ℕ) → (Fin n → Site) → Bool
  | 0, _, _ => false
  | n + 1, i, η => t.op (t.loc i (η 0)) (t.val n (i + 1) (Fin.tail η))

/-- The number with the given binary digits, the least significant one being the first. -/
def enc (l : List Bool) : ℕ := List.rec 0 (fun b _ ih => Nat.add (Nat.mul 2 ih) (Bool.rec 0 1 b)) l

/-- The bits of a pair on the sites `i, …, i + n - 1` as one number. -/
def state (T : List Test) (n i : ℕ) (η : Fin n → Site) : ℕ := enc (T.map fun t => t.val n i η)

lemma enc_cons (b : Bool) (l : List Bool) : enc (b :: l) = 2 * enc l + b.toNat := by cases b <;> rfl

lemma testBit_enc (l : List Bool) (j : ℕ) : (enc l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [enc]
  | cons b l ih =>
    rw [enc_cons]
    cases j with
    | zero => cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      cases b
      · simp
      · simp only [Bool.toNat_true]; omega

lemma join_enc (T : List Test) (f g : Test → Bool) :
    join (enc (T.map fun t => t.isXor)) (enc (T.map fun t => !t.isXor)) (enc (T.map f)) (enc (T.map g)) =
      enc (T.map fun t => t.op (f t) (g t)) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change ((((enc (T.map f)) ^^^ (enc (T.map g))) &&& _) ||| (((enc (T.map f)) ||| (enc (T.map g))) &&& _)).testBit j = _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_enc, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases T[j]? with
  | none => simp
  | some t => cases h : t.isXor <;> simp [Test.op, h]

lemma state_succ (T : List Test) (n i : ℕ) (η : Fin (n + 1) → Site) :
    state T (n + 1) i η = join (enc (T.map fun t => t.isXor)) (enc (T.map fun t => !t.isXor))
      (enc (T.map fun t => t.loc i (η 0))) (state T n (i + 1) (Fin.tail η)) := by
  rw [state, state, join_enc]
  rfl

/-! ## The distribution of the bits -/

/-- The distribution of the bits on the site `i`. -/
def siteDist (T : List Test) (i : ℕ) : List (ℕ × ℕ) :=
  (collect (sites.map fun x => (enc (T.map fun t => t.loc i x), 1)) .nil).toList []

/-- `K l`, where `l` is the distribution of the bits on the sites `i, …, i + n - 1`. -/
def dist (T : List Test) (mx mo n : ℕ) : ℕ → (List (ℕ × ℕ) → ℕ) → ℕ :=
  Nat.rec (fun _ K => K [(0, 1)]) (fun _ ih i K => ih (Nat.succ i) fun M => forceList (siteDist T i) fun S =>
    forceList ((conv mx mo M S .nil).toList []) K) n

/-- `a` plus the sum of `c * 2 ^ φ (join s x)` over the distribution `B`. -/
def last (mx mo : ℕ) (φ : ℕ → ℕ) (s c : ℕ) (B : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (fun a => a) (fun x _ ih a =>
    force (Nat.add a (Nat.shiftLeft (Nat.mul c x.2) (φ (join mx mo s x.1)))) ih) B

/-- The sum of `last` over a second distribution. -/
def lastAll (mx mo : ℕ) (φ : ℕ → ℕ) (B l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (fun a => a) (fun x _ ih a => force (last mx mo φ x.1 x.2 B a) ih) l

/-- The sum of `2 ^ φ (state)` over all pairs on `n + 1` sites. -/
def total (T : List Test) (n : ℕ) (φ : ℕ → ℕ) : ℕ :=
  force (enc (T.map fun t => t.isXor)) fun mx => force (enc (T.map fun t => !t.isXor)) fun mo =>
    dist T mx mo n 1 fun M => forceList (siteDist T 0) fun S => lastAll mx mo φ M S 0

lemma mass_siteDist (φ : ℕ → ℕ) (T : List Test) (i : ℕ) :
    listMass φ (siteDist T i) = ∑ x, φ (enc (T.map fun t => t.loc i x)) := by
  have h : ∀ l : List Site, listMass φ (l.map fun x => (enc (T.map fun t => t.loc i x), 1)) =
      (l.map fun x => φ (enc (T.map fun t => t.loc i x))).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, listMass_cons, ih, one_mul, List.map_cons, List.sum_cons]
  rw [siteDist, Tree.mass_toList, mass_collect, ← sum_sites, h, listMass_nil, add_zero]
  exact add_zero _

lemma sum_cons_state {n : ℕ} (T : List Test) (i : ℕ) (φ : ℕ → ℕ) :
    ∑ x, ∑ η : Fin n → Site, φ (join (enc (T.map fun t => t.isXor)) (enc (T.map fun t => !t.isXor))
      (enc (T.map fun t => t.loc i x)) (state T n (i + 1) η)) = ∑ η : Fin (n + 1) → Site, φ (state T (n + 1) i η) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) => Site).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [state_succ]
  simp [Fin.consEquiv]

lemma dist_spec (T : List Test) (n i : ℕ) : ∃ M : List (ℕ × ℕ),
    (∀ K, dist T (enc (T.map fun t => t.isXor)) (enc (T.map fun t => !t.isXor)) n i K = K M) ∧
      ∀ φ, listMass φ M = ∑ η : Fin n → Site, φ (state T n i η) := by
  induction n generalizing i with
  | zero =>
    refine ⟨[(0, 1)], fun _ => rfl, fun φ => ?_⟩
    have h : state T 0 i (fun j => j.elim0) = 0 := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [state, testBit_enc]
      simp only [Test.val, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.zero_testBit]
      cases T[j]? <;> rfl
    have h1 : ∀ η : Fin 0 → Site, φ (state T 0 i η) = φ 0 := fun η => by rw [Subsingleton.elim η fun j => j.elim0, h]
    simp [h1]
  | succ n ih =>
    obtain ⟨M, hM, hφ⟩ := ih (i + 1)
    refine ⟨(conv (enc (T.map fun t => t.isXor)) (enc (T.map fun t => !t.isXor)) M (siteDist T i) .nil).toList [],
      fun K => ?_, fun φ => ?_⟩
    · change dist T _ _ n (i + 1)
        (fun M => forceList (siteDist T i) fun S => forceList ((conv _ _ M S .nil).toList []) K)
        = _
      rw [hM, forceList_eq, forceList_eq]
    · rw [Tree.mass_toList, mass_conv, listMass_nil, add_zero, mass_siteDist, ← sum_cons_state]
      simp only [Tree.mass, add_zero, hφ]

lemma last_eq (mx mo : ℕ) (φ : ℕ → ℕ) (s c : ℕ) (B : List (ℕ × ℕ)) (a : ℕ) :
    last mx mo φ s c B a = a + c * listMass (fun x => 2 ^ φ (join mx mo s x)) B := by
  induction B generalizing a with
  | nil => simp [last]
  | cons x l ih =>
    change force (Nat.add a (Nat.shiftLeft (Nat.mul c x.2) (φ (join mx mo s x.1)))) (last mx mo φ s c l) = _
    rw [force_eq, ih, listMass_cons]
    change a + (c * x.2) <<< _ + _ = _
    rw [Nat.shiftLeft_eq]
    ring

lemma lastAll_eq (mx mo : ℕ) (φ : ℕ → ℕ) (B l : List (ℕ × ℕ)) (a : ℕ) :
    lastAll mx mo φ B l a = a + listMass (fun s => listMass (fun x => 2 ^ φ (join mx mo s x)) B) l := by
  induction l generalizing a with
  | nil => simp [lastAll]
  | cons x l ih =>
    change force (last mx mo φ x.1 x.2 B a) (lastAll mx mo φ B l) = _
    rw [force_eq, ih, last_eq, listMass_cons]
    ring

/-- The algorithm computes the sum of `2 ^ φ (state)` over all pairs. -/
theorem total_eq_sum (T : List Test) (n : ℕ) (φ : ℕ → ℕ) :
    total T n φ = ∑ η : Fin (n + 1) → Site, 2 ^ φ (state T (n + 1) 0 η) := by
  obtain ⟨M, hM, hφ⟩ := dist_spec T n 1
  rw [total, force_eq, force_eq, hM, forceList_eq, lastAll_eq, zero_add, mass_siteDist,
    ← sum_cons_state T 0 fun s => 2 ^ φ s]
  simp only [hφ]

/-! ## Reading off the counts -/

lemma sum_pow_split {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B j : ℕ) :
    ∑ x ∈ s.filter (fun x => j ≤ f x), B ^ (f x - j) =
      (s.filter fun x => f x = j).card + B * ∑ x ∈ s.filter (fun x => j + 1 ≤ f x), B ^ (f x - (j + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun x => j ≤ f x) (fun x => f x = j), Finset.filter_filter,
    Finset.filter_filter, Finset.mul_sum, Finset.card_eq_sum_ones]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun x _ => by omega) fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2, Nat.sub_self, pow_zero]
  · refine Finset.sum_congr (Finset.filter_congr fun x _ => by omega) fun x hx => ?_
    have := (Finset.mem_filter.1 hx).2
    rw [← pow_succ']
    congr 1
    omega

lemma sum_pow_div {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℕ} (hB : s.card < B) (j : ℕ) :
    (∑ x ∈ s, B ^ f x) / B ^ j = ∑ x ∈ s.filter (fun x => j ≤ f x), B ^ (f x - j) := by
  have hB0 : 0 < B := by omega
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, sum_pow_split, Nat.add_mul_div_left _ _ hB0, Nat.div_eq_of_lt, zero_add]
    exact (Finset.card_filter_le _ _).trans_lt hB

/-- The numbers of elements with a given value of `f` are the digits of the sum of the powers `B ^ f x`. -/
theorem card_digit {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℕ} (hB : s.card < B) (j : ℕ) :
    (s.filter fun x => f x = j).card = (∑ x ∈ s, B ^ f x) / B ^ j % B := by
  rw [sum_pow_div s f hB j, sum_pow_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact (Finset.card_filter_le _ _).trans_lt hB

/-! ## Labels and local values -/

/-- A bit as an element of `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := bif b then 1 else 0

/-- Two bits as an element of `ZMod 2 × ZMod 2`. -/
def toZZ (b : Bool × Bool) : ZMod 2 × ZMod 2 := (toZ b.1, toZ b.2)

/-- The bits as the two labels of a pair. -/
def toPair {n : ℕ} (η : Fin n → Site) : LabelPair n := (fun k => toZZ (η k).1, fun k => toZZ (η k).2)

lemma toZZ_injective : Function.Injective toZZ := by decide

lemma toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by revert a b; decide

lemma toZZ_surjective : Function.Surjective toZZ := by decide

lemma toPair_bijective {n : ℕ} : Function.Bijective (toPair (n := n)) := by
  refine ⟨fun η η' h => ?_, fun ω => ?_⟩
  · funext k
    exact Prod.ext (toZZ_injective (congrFun (congrArg Prod.fst h) k))
      (toZZ_injective (congrFun (congrArg Prod.snd h) k))
  · choose f hf using fun k => toZZ_surjective (ω.1 k)
    choose g hg using fun k => toZZ_surjective (ω.2 k)
    exact ⟨fun k => (f k, g k), Prod.ext (funext hf) (funext hg)⟩

/-- The values at the sites of a label that depends on a pair. -/
abbrev Loc := ℕ → Site → Bool × Bool

/-- The label with the local values `f`. -/
def Loc.label {n : ℕ} (f : Loc) (η : Fin n → Site) : PauliLabel n := fun k => toZZ (f k (η k))

/-- The label with the binary digits of `V`: the site `k` uses the digits `2 k` and `2 k + 1`. -/
def fixed (V : ℕ) : Loc := fun i _ => (Nat.testBit V (2 * i), Nat.testBit V (2 * i + 1))

/-- The first label of the pair. -/
def fstL : Loc := fun _ x => x.1

/-- The second label of the pair. -/
def sndL : Loc := fun _ x => x.2

/-- The label zero. -/
def zeroL : Loc := fun _ _ => (false, false)

/-- The sum of two labels. -/
def addL (f g : Loc) : Loc := fun i x => (xor (f i x).1 (g i x).1, xor (f i x).2 (g i x).2)

/-- The restriction of a label to the block `b` of the layer `ℓ`. -/
def onB (ℓ b : ℕ) (f : Loc) : Loc := fun i x => bif Nat.beq (Nat.div (Nat.add i ℓ) 2) b then f i x else (false, false)

/-- The symplectic product of two labels. -/
def symT (f g : Loc) : Test := ⟨true, fun i x => xor ((f i x).1 && (g i x).2) ((f i x).2 && (g i x).1)⟩

/-- Two labels are different. -/
def neT (f g : Loc) : Test := ⟨false, fun i x => xor (f i x).1 (g i x).1 || xor (f i x).2 (g i x).2⟩

lemma val_xor {t : Test} (h : t.isXor = true) (n i : ℕ) (η : Fin n → Site) :
    toZ (t.val n i η) = ∑ k : Fin n, toZ (t.loc (i + k) (η k)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, Test.val, Test.op, ite_eq_left h, toZ_xor, ih]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, Fin.tail]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show i + 1 + (k : ℕ) = i + (k + 1) by ring]

lemma val_or {t : Test} (h : t.isXor = false) (n i : ℕ) (η : Fin n → Site) :
    t.val n i η = true ↔ ∃ k : Fin n, t.loc (i + k) (η k) = true := by
  induction n generalizing i with
  | zero => simp [Test.val]
  | succ n ih =>
    rw [Fin.exists_fin_succ, Test.val, Test.op, ite_eq_right (by simp [h]), Bool.or_eq_true, ih]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, Fin.tail]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    rw [show i + 1 + (k : ℕ) = i + (k + 1) by ring]

lemma val_symT {n : ℕ} (f g : Loc) (η : Fin n → Site) :
    toZ ((symT f g).val n 0 η) = sympl (f.label η) (g.label η) := by
  have h : ∀ a b : Bool × Bool, toZ (xor (a.1 && b.2) (a.2 && b.1)) =
      (toZZ a).1 * (toZZ b).2 + (toZZ a).2 * (toZZ b).1 := by decide
  rw [val_xor rfl, sympl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zero_add]
  exact h _ _

lemma val_neT {n : ℕ} (f g : Loc) (η : Fin n → Site) :
    (neT f g).val n 0 η = !decide (f.label η = g.label η) := by
  have h : ∀ a b : Bool × Bool, (xor a.1 b.1 || xor a.2 b.2) = true ↔ toZZ a ≠ toZZ b := by decide
  rw [Bool.eq_iff_iff, val_or rfl, Bool.not_eq_true', decide_eq_false_iff_not, funext_iff, not_forall]
  refine exists_congr fun k => ?_
  rw [zero_add]
  exact h _ _

lemma label_addL {n : ℕ} (f g : Loc) (η : Fin n → Site) : (addL f g).label η = f.label η + g.label η := by
  have h : ∀ a b : Bool × Bool, toZZ (xor a.1 b.1, xor a.2 b.2) = toZZ a + toZZ b := by decide
  exact funext fun k => h _ _

lemma label_zeroL {n : ℕ} (η : Fin n → Site) : zeroL.label η = 0 := rfl

lemma label_onB {n : ℕ} (ℓ b : ℕ) (f : Loc) (η : Fin n → Site) :
    (onB ℓ b f).label η = fun k : Fin n => if blockIdx ℓ k = b then f.label η k else 0 := by
  funext k
  change toZZ (bif Nat.beq (((k : ℕ) + ℓ) / 2) b then _ else _) = _
  rw [blockIdx]
  by_cases h : ((k : ℕ) + ℓ) / 2 = b
  · rw [ite_eq_left h, h, Nat.beq_refl]; rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)]; rfl

/-! ## The relation of two pairs from its bits -/

/-- The bits that determine the relation between the pairs `(P, Q)` and `(R, S)`. -/
def relT (P Q R S : Loc) : List Test :=
  [symT P R, symT P S, symT Q R, symT Q S,
    neT P R, neT P S, neT P (addL R S), neT Q R, neT Q S, neT Q (addL R S),
    neT (addL P Q) R, neT (addL P Q) S, neT (addL P Q) (addL R S)]

/-- The number `pairCode` as a function of the four products and the nine inequalities. -/
def codeOfBits (a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ : Bool) : ℕ :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat
    + (bif e₁ then 0 else 16) + (bif e₂ then 0 else 32) + (bif e₃ then 0 else 64)
    + (bif e₄ then 0 else 128) + (bif e₅ then 0 else 256) + (bif e₆ then 0 else 512)
    + (bif e₇ then 0 else 1024) + (bif e₈ then 0 else 2048) + (bif e₉ then 0 else 4096)

/-- The number `relCode` as a function of the same bits. -/
def relCodeOfBits (a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ : Bool) : ℕ :=
  min (min (codeOfBits a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉) (codeOfBits c d a b e₄ e₅ e₆ e₁ e₂ e₃ e₇ e₈ e₉))
    (min (codeOfBits b a d c e₂ e₁ e₃ e₅ e₄ e₆ e₈ e₇ e₉) (codeOfBits d c b a e₅ e₄ e₆ e₂ e₁ e₃ e₈ e₇ e₉))

/-- The number with the bits of `relT`, for the pairs with a given code. -/
def relTableEntry (i : ℕ) (a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ : Bool) : ℕ :=
  Nat.shiftLeft (Nat.xor i 16) (Nat.mul 5 (enc [a, b, c, d, !e₁, !e₂, !e₃, !e₄, !e₅, !e₆, !e₇, !e₈, !e₉]))

/-- A table with entries of five bits: the entry with the number `enc b` is `i xor 16`, where `i` is the relation with
the bits `b`. -/
def relTable : ℕ :=
  (List.range 17).foldl (fun t i => force (relCodes.getD i 0) fun c =>
      let b := Nat.testBit c
      Nat.lor t (Nat.lor (Nat.lor
        (relTableEntry i (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12))
        (relTableEntry i (b 2) (b 3) (b 0) (b 1) (b 7) (b 8) (b 9) (b 4) (b 5) (b 6) (b 10) (b 11) (b 12)))
        (Nat.lor
        (relTableEntry i (b 1) (b 0) (b 3) (b 2) (b 5) (b 4) (b 6) (b 8) (b 7) (b 9) (b 11) (b 10) (b 12))
        (relTableEntry i (b 3) (b 2) (b 1) (b 0) (b 8) (b 7) (b 9) (b 5) (b 4) (b 6) (b 11) (b 10) (b 12))))) 0

/-- The relation with the bits `s`. -/
def relOf (rt s : ℕ) : ℕ := Nat.xor (Nat.land (Nat.shiftRight rt (Nat.mul 5 s)) 31) 16

lemma relOf_enc : ∀ a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ : Bool,
    Nat.beq (relOf relTable (enc [a, b, c, d, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]))
      (codeIndex (relCodeOfBits a b c d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉)) = true := by
  decide +kernel

lemma toNat_of_toZ {b : Bool} {x : ZMod 2} (h : toZ b = x) : x.val = b.toNat := by
  subst h; cases b <;> rfl

lemma cond_not_decide {p : Prop} [Decidable p] (c : ℕ) : (bif !decide p then 0 else c) = if p then c else 0 := by
  by_cases h : p <;> simp [h]

lemma codeOfBits_eq {n : ℕ} {P Q R S : PauliLabel n} {a b c d : Bool} (ha : toZ a = sympl P R) (hb : toZ b = sympl P S)
    (hc : toZ c = sympl Q R) (hd : toZ d = sympl Q S) :
    codeOfBits a b c d (!decide (P = R)) (!decide (P = S)) (!decide (P = R + S)) (!decide (Q = R)) (!decide (Q = S))
      (!decide (Q = R + S)) (!decide (P + Q = R)) (!decide (P + Q = S)) (!decide (P + Q = R + S)) =
        pairCode P Q R S := by
  rw [pairCode, toNat_of_toZ ha, toNat_of_toZ hb, toNat_of_toZ hc, toNat_of_toZ hd]
  simp only [codeOfBits, cond_not_decide]

/-- The relation between two pairs is read off from the bits of `relT`. -/
theorem relOf_state {n : ℕ} (P Q R S : Loc) (η : Fin n → Site) :
    relOf relTable (state (relT P Q R S) n 0 η) = rel (P.label η, Q.label η) (R.label η, S.label η) := by
  refine (Nat.eq_of_beq_eq_true (relOf_enc _ _ _ _ _ _ _ _ _ _ _ _ _)).trans ?_
  rw [rel, relCode, relCodeOfBits]
  simp only [val_neT, label_addL]
  have h1 := val_symT P R η
  have h2 := val_symT P S η
  have h3 := val_symT Q R η
  have h4 := val_symT Q S η
  rw [codeOfBits_eq h1 h2 h3 h4]
  have e1 := codeOfBits_eq h3 h4 h1 h2
  have e2 := codeOfBits_eq h2 h1 h4 h3
  have e3 := codeOfBits_eq h4 h3 h2 h1
  rw [add_comm (Q.label η) (P.label η)] at e1 e3
  rw [add_comm (S.label η) (R.label η)] at e2 e3
  rw [e1, e2, e3]

/-! ## Blocks -/

/-- The restriction of a label to the block `b` of the layer `ℓ`. -/
def res {n : ℕ} (ℓ b : ℕ) (p : PauliLabel n) : PauliLabel n := fun k => if blockIdx ℓ k = b then p k else 0

lemma res_eq_zero_iff {n : ℕ} {ℓ b : ℕ} {p : PauliLabel n} :
    res ℓ b p = 0 ↔ ∀ k : Fin n, blockIdx ℓ k = b → p k = 0 := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  by_cases h : blockIdx ℓ k = b <;> simp [res, h]

lemma res_eq_iff {n : ℕ} {ℓ b : ℕ} {p q : PauliLabel n} :
    res ℓ b p = res ℓ b q ↔ ∀ k : Fin n, blockIdx ℓ k = b → p k = q k := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  by_cases h : blockIdx ℓ k = b <;> simp [res, h]

lemma sympl_res {n : ℕ} (ℓ b : ℕ) (p q : PauliLabel n) : sympl (res ℓ b p) (res ℓ b q) =
    ∑ k : Fin n, if blockIdx ℓ k = b then (p k).1 * (q k).2 + (p k).2 * (q k).1 else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : blockIdx ℓ k = b <;> simp [res, h]

lemma blockDigit_eq {n : ℕ} (ℓ b : ℕ) (ω : LabelPair n) : blockDigit ℓ b ω =
    if res ℓ b ω.1 = 0 then if res ℓ b ω.2 = 0 then 0 else 1
    else if res ℓ b ω.2 = 0 then 2 else if res ℓ b ω.1 = res ℓ b ω.2 then 3
    else if sympl (res ℓ b ω.1) (res ℓ b ω.2) = 0 then 4 else 5 := by
  simp only [blockDigit, res_eq_zero_iff, res_eq_iff, sympl_res]

/-- The digit of a block from the parity of the product and the bits `R ≠ 0`, `S ≠ 0`, `R ≠ S`. -/
def digOf (a r s d : Bool) : ℕ :=
  bif r then bif s then bif d then bif a then 5 else 4 else 3 else 2 else bif s then 1 else 0

/-- The bits that determine the digit of the block `b` of the layer `ℓ`. -/
def blkT (ℓ b : ℕ) : List Test :=
  [symT (onB ℓ b fstL) (onB ℓ b sndL), neT (onB ℓ b fstL) zeroL, neT (onB ℓ b sndL) zeroL,
    neT (onB ℓ b fstL) (onB ℓ b sndL)]

lemma toZ_eq_zero {b : Bool} : toZ b = 0 ↔ b = false := by revert b; decide

lemma digOf_eq {n : ℕ} (ℓ b : ℕ) (η : Fin n → Site) :
    digOf ((symT (onB ℓ b fstL) (onB ℓ b sndL)).val n 0 η) ((neT (onB ℓ b fstL) zeroL).val n 0 η)
      ((neT (onB ℓ b sndL) zeroL).val n 0 η) ((neT (onB ℓ b fstL) (onB ℓ b sndL)).val n 0 η) =
      blockDigit ℓ b (toPair η) := by
  have h := val_symT (onB ℓ b fstL) (onB ℓ b sndL) η
  simp only [val_neT]
  rw [label_onB, label_onB] at h ⊢
  rw [blockDigit_eq, label_zeroL]
  change _ = sympl (res ℓ b (toPair η).1) (res ℓ b (toPair η).2) at h
  change digOf _ (!decide (res ℓ b (toPair η).1 = 0)) (!decide (res ℓ b (toPair η).2 = 0))
    (!decide (res ℓ b (toPair η).1 = res ℓ b (toPair η).2)) = _
  simp only [← h, toZ_eq_zero]
  generalize (symT (onB ℓ b fstL) (onB ℓ b sndL)).val n 0 η = a
  by_cases h1 : res ℓ b (toPair η).1 = 0 <;> by_cases h2 : res ℓ b (toPair η).2 = 0 <;>
    by_cases h3 : res ℓ b (toPair η).1 = res ℓ b (toPair η).2 <;> cases a <;> simp [h1, h2, h3, digOf]

/-- The digit after the exchange of the two labels. -/
def swapDig (d : ℕ) : ℕ := if d = 1 then 2 else if d = 2 then 1 else d

lemma blockDigit_swap {n : ℕ} (ℓ b : ℕ) (ω : LabelPair n) : blockDigit ℓ b ω.swap = swapDig (blockDigit ℓ b ω) := by
  have h : res ℓ b ω.2 = res ℓ b ω.1 ↔ res ℓ b ω.1 = res ℓ b ω.2 := eq_comm
  rw [blockDigit_eq, blockDigit_eq, Prod.fst_swap, Prod.snd_swap, sympl_comm (res ℓ b ω.2)]
  simp only [h]
  split_ifs <;> simp_all [swapDig]

lemma sympl_revLabel {n : ℕ} (p q : PauliLabel n) : sympl (revLabel p) (revLabel q) = sympl p q :=
  Equiv.sum_comp Fin.revPerm fun k => (p k).1 * (q k).2 + (p k).2 * (q k).1

lemma revLabel_injective {n : ℕ} : Function.Injective (revLabel (n := n)) := fun p q h => by
  funext k
  have := congrFun h k.rev
  simpa [revLabel] using this

lemma res_revLabel {n : ℕ} (hn : Even n) {ℓ b : ℕ} (hℓ : ℓ < 2) (hb : b < numBlocks n ℓ) (p : PauliLabel n) :
    res ℓ b (revLabel p) = revLabel (res ℓ (numBlocks n ℓ - 1 - b) p) := by
  obtain ⟨m, rfl⟩ := hn
  funext k
  have hk := k.isLt
  have h : blockIdx ℓ k = b ↔ blockIdx ℓ k.rev = numBlocks (m + m) ℓ - 1 - b := by
    simp only [blockIdx, numBlocks, Fin.val_rev] at hb ⊢
    omega
  simp only [res, revLabel, h]

lemma blockDigit_rev {n : ℕ} (hn : Even n) {ℓ b : ℕ} (hℓ : ℓ < 2) (hb : b < numBlocks n ℓ) (ω : LabelPair n) :
    blockDigit ℓ b (revPair ω) = blockDigit ℓ (numBlocks n ℓ - 1 - b) ω := by
  have h0 : ∀ p : PauliLabel n, revLabel p = 0 ↔ p = 0 := fun p =>
    ⟨fun h => revLabel_injective (h.trans (by rfl)), fun h => by rw [h]; rfl⟩
  rw [blockDigit_eq, blockDigit_eq]
  simp only [revPair, res_revLabel hn hℓ hb, sympl_revLabel, h0, revLabel_injective.eq_iff]

/-- The canonical word as a function of the digits of at most four blocks. -/
def canonD (nb : ℕ) (flip : Bool) (ds : List ℕ) : ℕ :=
  let w := ds.take nb
  let v := w.map swapDig
  if flip then min (min (digitsToNat w) (digitsToNat v)) (min (digitsToNat w.reverse) (digitsToNat v.reverse))
  else min (digitsToNat w) (digitsToNat v)

/-- The digits of the first four blocks. -/
def digits {n : ℕ} (ℓ : ℕ) (ω : LabelPair n) : List ℕ :=
  [blockDigit ℓ 0 ω, blockDigit ℓ 1 ω, blockDigit ℓ 2 ω, blockDigit ℓ 3 ω]

lemma blockWord_eq {n : ℕ} {ℓ : ℕ} (h : numBlocks n ℓ ≤ 4) (ω : LabelPair n) :
    blockWord ℓ ω = (digits ℓ ω).take (numBlocks n ℓ) := by
  rw [blockWord]
  generalize numBlocks n ℓ = m at h
  interval_cases m <;> rfl

lemma digits_swap {n : ℕ} (ℓ : ℕ) (ω : LabelPair n) : digits ℓ ω.swap = (digits ℓ ω).map swapDig := by
  simp [digits, blockDigit_swap]

lemma blockWord_rev {n : ℕ} (hn : Even n) {ℓ : ℕ} (hℓ : ℓ < 2) (ω : LabelPair n) :
    blockWord ℓ (revPair ω) = (blockWord ℓ ω).reverse := by
  refine List.ext_getElem (by simp [blockWord]) fun b h1 h2 => ?_
  have hb : b < numBlocks n ℓ := by simpa [blockWord] using h1
  simp [blockWord, blockDigit_rev hn hℓ hb]

lemma canonWord_eq {n : ℕ} {flip : Bool} {ℓ : ℕ} (hn : flip = true → Even n) (hℓ : ℓ < 2) (h : numBlocks n ℓ ≤ 4)
    (ω : LabelPair n) : canonWord flip ℓ ω = canonD (numBlocks n ℓ) flip (digits ℓ ω) := by
  have h1 : wordCode ℓ ω = digitsToNat ((digits ℓ ω).take (numBlocks n ℓ)) := by rw [wordCode, blockWord_eq h]
  have h2 : wordCode ℓ ω.swap = digitsToNat (((digits ℓ ω).take (numBlocks n ℓ)).map swapDig) := by
    rw [wordCode, blockWord_eq h, digits_swap, List.map_take]
  cases flip with
  | false => simp only [canonWord, canonD, h1, h2, Bool.false_eq_true, ite_false]
  | true =>
    have h3 : ∀ ω : LabelPair n, wordCode ℓ (revPair ω) = digitsToNat (blockWord ℓ ω).reverse := fun ω => by
      rw [wordCode, blockWord_rev (hn rfl) hℓ]
    have h4 : (revPair ω).swap = revPair ω.swap := rfl
    simp only [canonWord, canonD, h4, h3, h1, h2, blockWord_eq h, digits_swap, List.map_take, ite_true]

/-- The condition on the digits for a pair of distinct commuting nonzero labels. -/
def validD (d₀ d₁ d₂ d₃ : ℕ) : Bool :=
  let r := fun d => Nat.ble 2 d
  let s := fun d => Nat.beq d 1 || Nat.ble 3 d
  let e := fun d => Nat.beq d 1 || Nat.beq d 2 || Nat.ble 4 d
  let a := fun d => Nat.beq d 5
  (r d₀ || r d₁ || r d₂ || r d₃) && (s d₀ || s d₁ || s d₂ || s d₃) && (e d₀ || e d₁ || e d₂ || e d₃) &&
    !(xor (a d₀) (xor (a d₁) (xor (a d₂) (a d₃))))

lemma exists_res {n : ℕ} {ℓ : ℕ} (h : numBlocks n ℓ ≤ 4) (p q : PauliLabel n) :
    p ≠ q ↔ res ℓ 0 p ≠ res ℓ 0 q ∨ res ℓ 1 p ≠ res ℓ 1 q ∨ res ℓ 2 p ≠ res ℓ 2 q ∨ res ℓ 3 p ≠ res ℓ 3 q := by
  constructor
  · intro hpq
    by_contra hc
    push Not at hc
    simp only [res_eq_iff] at hc
    refine hpq (funext fun k => ?_)
    have hk : blockIdx ℓ k < 4 := by
      have := k.isLt
      simp only [blockIdx, numBlocks] at h ⊢
      omega
    obtain ⟨h0, h1, h2, h3⟩ := hc
    generalize hb : blockIdx ℓ k = b at hk
    interval_cases b
    exacts [h0 k hb, h1 k hb, h2 k hb, h3 k hb]
  · rintro (h | h | h | h) rfl <;> exact h rfl

lemma sympl_eq_sum_res {n : ℕ} {ℓ : ℕ} (h : numBlocks n ℓ ≤ 4) (p q : PauliLabel n) :
    sympl p q = sympl (res ℓ 0 p) (res ℓ 0 q) + (sympl (res ℓ 1 p) (res ℓ 1 q) +
      (sympl (res ℓ 2 p) (res ℓ 2 q) + sympl (res ℓ 3 p) (res ℓ 3 q))) := by
  simp only [sympl_res, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : blockIdx ℓ k < 4 := by
    have := k.isLt
    simp only [blockIdx, numBlocks] at h ⊢
    omega
  generalize blockIdx ℓ k = b at hk
  interval_cases b <;> simp

lemma isPair_iff {n : ℕ} {ℓ : ℕ} (h : numBlocks n ℓ ≤ 4) (ω : LabelPair n) : IsPair ω ↔
    validD (blockDigit ℓ 0 ω) (blockDigit ℓ 1 ω) (blockDigit ℓ 2 ω) (blockDigit ℓ 3 ω) = true := by
  have hr : ∀ b, Nat.ble 2 (blockDigit ℓ b ω) = true ↔ res ℓ b ω.1 ≠ res ℓ b 0 := fun b => by
    rw [blockDigit_eq, show res ℓ b (0 : PauliLabel n) = 0 by simp [res_eq_zero_iff]]
    split_ifs <;> simp_all
  have hs : ∀ b, (Nat.beq (blockDigit ℓ b ω) 1 || Nat.ble 3 (blockDigit ℓ b ω)) = true ↔ res ℓ b ω.2 ≠ res ℓ b 0 := by
    intro b
    rw [blockDigit_eq, show res ℓ b (0 : PauliLabel n) = 0 by simp [res_eq_zero_iff]]
    split_ifs <;> simp_all
  have he : ∀ b, (Nat.beq (blockDigit ℓ b ω) 1 || Nat.beq (blockDigit ℓ b ω) 2 || Nat.ble 4 (blockDigit ℓ b ω)) = true ↔
      res ℓ b ω.1 ≠ res ℓ b ω.2 := by
    intro b
    rw [blockDigit_eq]
    split_ifs with h1 h2 h2 h3 h4
    · simp [h1, h2]
    · simp [h1, Ne.symm h2]
    · simp [h1, h2]
    · simp [h3]
    · simp [h3]
    · simp [h3]
  have ha : ∀ b, toZ (Nat.beq (blockDigit ℓ b ω) 5) = sympl (res ℓ b ω.1) (res ℓ b ω.2) := by
    intro b
    rw [blockDigit_eq]
    split_ifs with h1 h2 h2 h3 h4
    · simp [h1, toZ]
    · simp [h1, toZ]
    · simp [h2, toZ]
    · simp [h3, toZ]
    · simp [h4, toZ]
    · rcases zmod_two_cases (sympl (res ℓ b ω.1) (res ℓ b ω.2)) with h5 | h5
      · exact absurd h5 h4
      · rw [h5]; rfl
  simp only [validD, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← toZ_eq_zero, toZ_xor, ha]
  simp only [Bool.or_eq_true] at hr hs he
  simp only [hr, hs, he, or_assoc]
  rw [IsPair, exists_res h ω.1 0, exists_res h ω.2 0, exists_res h ω.1 ω.2, sympl_eq_sum_res h, and_assoc, and_assoc]

/-! ## The class of a pair from the digits -/

/-- The digit with the bits of `blkT`. -/
def digOfBits (u : ℕ) : ℕ := digOf (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2) (Nat.testBit u 3)

/-- A table with entries of six bits: the digits of two consecutive blocks. -/
def pairTable : ℕ :=
  (List.range 256).foldl (fun t u => force (Nat.lor t (Nat.shiftLeft
    (6 * digOfBits (Nat.land u 15) + digOfBits (Nat.shiftRight u 4)) (Nat.mul 6 u))) id) 0

/-- The digits of two consecutive blocks with the bits `u`. -/
def pairOf (pt u : ℕ) : ℕ := Nat.land (Nat.shiftRight pt (Nat.mul 6 u)) 63

lemma pairOf_enc : ∀ a b c d a' b' c' d' : Bool,
    pairOf pairTable (enc [a, b, c, d, a', b', c', d']) = 6 * digOf a b c d + digOf a' b' c' d' := by
  decide +kernel

/-- The digits of a word with `nb` letters. -/
def digitList (nb w : ℕ) : List ℕ := (List.range nb).map fun i => w / 10 ^ (nb - 1 - i) % 10

/-- The number with four digits in base six. -/
def pos (ds : List ℕ) : ℕ := 6 * (6 * (6 * ds.getD 0 0 + ds.getD 1 0) + ds.getD 2 0) + ds.getD 3 0

/-- A table with entries of eight bits. The entry of a pair in the class `j` of the list `wds` is `j + 1`, the entry of
other digits is `0`. -/
def classTable (nb : ℕ) (flip : Bool) (wds : List ℕ) : ℕ :=
  (List.range wds.length).foldl (fun t j =>
    let ds := digitList nb (wds.getD j 0)
    let e := fun l : List ℕ => Nat.shiftLeft (j + 1) (8 * pos l)
    let u := Nat.lor t (Nat.lor (e ds) (e (ds.map swapDig)))
    force (bif flip then Nat.lor u (Nat.lor (e ds.reverse) (e (ds.map swapDig).reverse)) else u) id) 0

/-- The entry of the class table for given digits. -/
def entry (ct i : ℕ) : ℕ := Nat.land (Nat.shiftRight ct (Nat.mul 8 i)) 255

/-- The entry of the class table for the bits `s` of four blocks. -/
def classOf (pt ct s : ℕ) : ℕ :=
  entry ct (Nat.add (Nat.mul 36 (pairOf pt (Nat.land s 255))) (pairOf pt (Nat.shiftRight s 8)))

/-- The entry `c` for the digits `d₀, …, d₃` is correct. -/
def entryOk (nb : ℕ) (flip : Bool) (wds : List ℕ) (c d₀ d₁ d₂ d₃ : ℕ) : Bool :=
  bif validD d₀ d₁ d₂ d₃ then
    Nat.rec (!wds.contains (canonD nb flip [d₀, d₁, d₂, d₃]))
      (fun j _ => Nat.blt j wds.length && Nat.beq (wds.getD j 0) (canonD nb flip [d₀, d₁, d₂, d₃])) c
  else Nat.beq c 0

/-- All entries of a class table are correct. -/
def tableOk (nb : ℕ) (flip : Bool) (wds : List ℕ) : Bool :=
  force (classTable nb flip wds) fun ct =>
    let r := fun b => if b < nb then List.range 6 else [0]
    (r 0).all fun d₀ => (r 1).all fun d₁ => (r 2).all fun d₂ => (r 3).all fun d₃ =>
      force (entry ct (pos [d₀, d₁, d₂, d₃])) fun c => entryOk nb flip wds c d₀ d₁ d₂ d₃

lemma blockDigit_lt {n : ℕ} (ℓ b : ℕ) (ω : LabelPair n) : blockDigit ℓ b ω < 6 := by
  rw [blockDigit_eq]; split_ifs <;> omega

lemma blockDigit_of_le {n : ℕ} {ℓ b : ℕ} (h : numBlocks n ℓ ≤ b) (ω : LabelPair n) : blockDigit ℓ b ω = 0 := by
  have h0 : ∀ p : PauliLabel n, res ℓ b p = 0 := fun p => res_eq_zero_iff.2 fun k hk => by
    have := k.isLt
    simp only [blockIdx, numBlocks] at h hk
    omega
  rw [blockDigit_eq, h0, h0, ite_eq_left rfl, ite_eq_left rfl]

/-- The class of a pair, increased by one, and `0` if the arguments are not distinct commuting nonzero labels. -/
def classIdx {n : ℕ} (flip : Bool) (ℓ : ℕ) (wds : List ℕ) (ω : LabelPair n) : ℕ :=
  entry (classTable (numBlocks n ℓ) flip wds) (pos (digits ℓ ω))

lemma classIdx_spec {n : ℕ} {flip : Bool} {ℓ : ℕ} {wds : List ℕ} (hn : flip = true → Even n) (hℓ : ℓ < 2)
    (h : numBlocks n ℓ ≤ 4) (ht : tableOk (numBlocks n ℓ) flip wds = true) (hw : wds.Nodup) (ω : LabelPair n)
    (j : Fin wds.length) :
    classIdx flip ℓ wds ω = j + 1 ↔ IsPair ω ∧ canonWord flip ℓ ω = wds.get j := by
  have hd : ∀ b, blockDigit ℓ b ω ∈ if b < numBlocks n ℓ then List.range 6 else [0] := fun b => by
    by_cases hb : b < numBlocks n ℓ
    · rw [ite_eq_left hb]; exact List.mem_range.2 (blockDigit_lt _ _ _)
    · rw [ite_eq_right hb, blockDigit_of_le (by omega)]; simp
  simp only [tableOk, force_eq, List.all_eq_true] at ht
  have h1 := ht _ (hd 0) _ (hd 1) _ (hd 2) _ (hd 3)
  change entryOk _ _ _ (classIdx flip ℓ wds ω) _ _ _ _ = true at h1
  rw [isPair_iff h, canonWord_eq hn hℓ h]
  rw [entryOk] at h1
  change (bif _ then Nat.rec (!wds.contains (canonD _ flip (digits ℓ ω))) (fun j _ => Nat.blt j wds.length &&
    Nat.beq (wds.getD j 0) (canonD _ flip (digits ℓ ω))) _ else _) = true at h1
  generalize canonD (numBlocks n ℓ) flip (digits ℓ ω) = w at h1 ⊢
  generalize classIdx flip ℓ wds ω = c at h1 ⊢
  cases hv : validD (blockDigit ℓ 0 ω) (blockDigit ℓ 1 ω) (blockDigit ℓ 2 ω) (blockDigit ℓ 3 ω) with
  | false =>
    rw [hv] at h1
    have h1 := Nat.eq_of_beq_eq_true h1
    simp [h1]
  | true =>
    rw [hv] at h1
    cases c with
    | zero =>
      have h1 : (!wds.contains w) = true := h1
      have h2 : w ∉ wds := by simpa using h1
      simp only [true_and]
      constructor
      · intro h; omega
      · intro h; exact absurd (h ▸ List.get_mem wds j) h2
    | succ i =>
      have h1 : (Nat.blt i wds.length && Nat.beq (wds.getD i 0) w) = true := h1
      rw [Bool.and_eq_true] at h1
      have h2 : i < wds.length := Nat.le_of_ble_eq_true h1.1
      have h3 := Nat.eq_of_beq_eq_true h1.2
      rw [List.getD_eq_getElem _ _ h2] at h3
      simp only [true_and, Nat.add_right_cancel_iff]
      rw [← h3, List.get_eq_getElem, hw.getElem_inj_iff]

/-! ## The bits of blocks and relations in one state -/

lemma enc_append (l l' : List Bool) : enc (l ++ l') = 2 ^ l.length * enc l' + enc l := by
  induction l with
  | nil => simp [enc]
  | cons b l ih => rw [List.cons_append, enc_cons, enc_cons, ih, List.length_cons]; ring

lemma enc_lt (l : List Bool) : enc l < 2 ^ l.length := by
  induction l with
  | nil => simp [enc]
  | cons b l ih => rw [enc_cons, List.length_cons, pow_succ]; have := b.toNat_le; omega

lemma land_enc (l l' : List Bool) : Nat.land (enc (l ++ l')) (2 ^ l.length - 1) = enc l := by
  change enc (l ++ l') &&& (2 ^ l.length - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, enc_append, Nat.mul_add_mod, Nat.mod_eq_of_lt (enc_lt l)]

lemma shiftRight_enc (l l' : List Bool) : Nat.shiftRight (enc (l ++ l')) l.length = enc l' := by
  change enc (l ++ l') >>> l.length = _
  rw [Nat.shiftRight_eq_div_pow, enc_append, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (enc_lt l), add_zero]

lemma land_state {n i : ℕ} (T T' : List Test) (η : Fin n → Site) :
    Nat.land (state (T ++ T') n i η) (2 ^ T.length - 1) = state T n i η := by
  have h := land_enc (T.map fun t => t.val n i η) (T'.map fun t => t.val n i η)
  rwa [← List.map_append, List.length_map] at h

lemma shiftRight_state {n i : ℕ} (T T' : List Test) (η : Fin n → Site) :
    Nat.shiftRight (state (T ++ T') n i η) T.length = state T' n i η := by
  have h := shiftRight_enc (T.map fun t => t.val n i η) (T'.map fun t => t.val n i η)
  rwa [← List.map_append, List.length_map] at h

/-- The bits that determine the digits of the first four blocks. -/
def layerT (ℓ : ℕ) : List Test := (blkT ℓ 0 ++ blkT ℓ 1) ++ (blkT ℓ 2 ++ blkT ℓ 3)

lemma pairOf_state {n : ℕ} (ℓ b b' : ℕ) (η : Fin n → Site) : pairOf pairTable (state (blkT ℓ b ++ blkT ℓ b') n 0 η) =
    6 * blockDigit ℓ b (toPair η) + blockDigit ℓ b' (toPair η) := by
  rw [← digOf_eq, ← digOf_eq]
  exact pairOf_enc _ _ _ _ _ _ _ _

lemma pos_digits {n : ℕ} (ℓ : ℕ) (ω : LabelPair n) : pos (digits ℓ ω) =
    Nat.add (Nat.mul 36 (6 * blockDigit ℓ 0 ω + blockDigit ℓ 1 ω)) (6 * blockDigit ℓ 2 ω + blockDigit ℓ 3 ω) := by
  have h : ∀ a b c d : ℕ, pos [a, b, c, d] = Nat.add (Nat.mul 36 (6 * a + b)) (6 * c + d) := fun a b c d => by
    simp only [pos, List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq, Nat.mul_eq]
    ring
  exact h _ _ _ _

lemma classOf_state {n : ℕ} (flip : Bool) (ℓ : ℕ) (wds : List ℕ) (η : Fin n → Site) :
    classOf pairTable (classTable (numBlocks n ℓ) flip wds) (state (layerT ℓ) n 0 η) =
      classIdx flip ℓ wds (toPair η) := by
  rw [classOf, layerT]
  have h1 := land_state (i := 0) (blkT ℓ 0 ++ blkT ℓ 1) (blkT ℓ 2 ++ blkT ℓ 3) η
  have h2 := shiftRight_state (i := 0) (blkT ℓ 0 ++ blkT ℓ 1) (blkT ℓ 2 ++ blkT ℓ 3) η
  have h3 : (blkT ℓ 0 ++ blkT ℓ 1).length = 8 := by simp [blkT]
  rw [h3, show 2 ^ 8 - 1 = 255 by norm_num] at h1
  rw [h3] at h2
  rw [h1, h2, pairOf_state, pairOf_state, classIdx, pos_digits]

/-! ## Counts from the algorithm -/

/-- The digit `j` of `T` in base `2 ^ 25`. -/
def digitAt (T j : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 25 j)) 33554431

lemma digitAt_eq (T j : ℕ) : digitAt T j = T / 2 ^ (25 * j) % 2 ^ 25 := by
  change T >>> (25 * j) &&& 33554431 = _
  rw [show (33554431 : ℕ) = 2 ^ 25 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

lemma card_site : Fintype.card Site = 16 := rfl

/-- The number of local values on `m + 1` sites with `g (state) = j` is a digit of `total`. -/
theorem card_state {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (T : List Test) (g : ℕ → ℕ) (j : ℕ) :
    (Finset.univ.filter fun η : Fin (m + 1) → Site => g (state T (m + 1) 0 η) = j).card =
      digitAt (total T m fun s => 25 * g s) j := by
  have hB : (Finset.univ : Finset (Fin (m + 1) → Site)).card < 2 ^ 25 := by
    rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_site]
  rw [digitAt_eq, total_eq_sum, card_digit _ (fun η => g (state T (m + 1) 0 η)) hB j]
  simp only [pow_mul]

/-- The number of pairs with a property is a digit of `total`, if the property is read off from the bits. -/
theorem card_pairs {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (P : LabelPair (m + 1) → Prop) [DecidablePred P]
    (T : List Test) (g : ℕ → ℕ) (j : ℕ)
    (h : ∀ η : Fin (m + 1) → Site, IsPair (toPair η) ∧ P (toPair η) ↔ g (state T (m + 1) 0 η) = j) :
    ((pairs (m + 1)).filter P).card = digitAt (total T m fun s => 25 * g s) j := by
  rw [← card_state hm, pairs, Finset.filter_filter]
  refine (Finset.card_equiv (Equiv.ofBijective toPair toPair_bijective) fun η => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.ofBijective_apply]
  exact (h η).symm

lemma land_state' {n k : ℕ} (T T' : List Test) (η : Fin n → Site) (hk : 2 ^ T.length - 1 = k) :
    Nat.land (state (T ++ T') n 0 η) k = state T n 0 η := by
  rw [← hk]
  exact land_state T T' η

lemma shiftRight_state' {n k : ℕ} (T T' : List Test) (η : Fin n → Site) (hk : T.length = k) :
    Nat.shiftRight (state (T ++ T') n 0 η) k = state T' n 0 η := by
  rw [← hk]
  exact shiftRight_state T T' η

/-- The bits that say whether a pair consists of distinct commuting nonzero labels. -/
def pairT : List Test := [symT fstL sndL, neT fstL zeroL, neT sndL zeroL, neT fstL sndL]

lemma enc_four_eq : ∀ a b c d : Bool, enc [a, b, c, d] = 14 ↔ a = false ∧ b = true ∧ c = true ∧ d = true := by
  decide

lemma pairT_iff {n : ℕ} (η : Fin n → Site) : state pairT n 0 η = 14 ↔ IsPair (toPair η) := by
  show _ ↔ IsPair (fstL.label η, sndL.label η)
  have h1 := val_symT fstL sndL η
  change enc [(symT fstL sndL).val n 0 η, (neT fstL zeroL).val n 0 η, (neT sndL zeroL).val n 0 η,
    (neT fstL sndL).val n 0 η] = 14 ↔ _
  rw [enc_four_eq, val_neT, val_neT, val_neT, ← toZ_eq_zero, h1, label_zeroL]
  simp only [IsPair, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]
  tauto

lemma length_relT (P Q R S : Loc) : (relT P Q R S).length = 13 := rfl

lemma length_layerT (ℓ : ℕ) : (layerT ℓ).length = 16 := rfl

lemma classOf_le (pt ct s : ℕ) : classOf pt ct s ≤ 255 := by
  change _ &&& 255 ≤ 255
  exact Nat.and_le_right

/-- The index `289 u + 17 i + l` of a pair with the bits `u` of `pairT`, the relation `i` to the first fixed pair and
the relation `l` from the second fixed pair, from the bits of `relT ++ (relT ++ pairT)`. -/
def keyP (rt s : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul 289 (Nat.shiftRight (Nat.shiftRight s 13) 13)) (Nat.mul 17 (relOf rt (Nat.land s 8191))))
    (relOf rt (Nat.land (Nat.shiftRight s 13) 8191))

lemma keyP_iff {n : ℕ} (P Q R S : Loc) (η : Fin n → Site) (i l : Fin 17) :
    keyP relTable (state (relT P Q fstL sndL ++ (relT fstL sndL R S ++ pairT)) n 0 η) = 289 * 14 + 17 * i + l ↔
      IsPair (toPair η) ∧ (rel (P.label η, Q.label η) (toPair η) = i ∧ rel (toPair η) (R.label η, S.label η) = l) := by
  have h1 : Nat.land (state (relT P Q fstL sndL ++ (relT fstL sndL R S ++ pairT)) n 0 η) 8191 =
      state (relT P Q fstL sndL) n 0 η :=
    land_state' _ _ η (by rw [length_relT]; norm_num)
  have h2 : Nat.shiftRight (state (relT P Q fstL sndL ++ (relT fstL sndL R S ++ pairT)) n 0 η) 13 =
      state (relT fstL sndL R S ++ pairT) n 0 η := shiftRight_state' _ _ η (length_relT _ _ _ _)
  have h3 : Nat.land (state (relT fstL sndL R S ++ pairT) n 0 η) 8191 = state (relT fstL sndL R S) n 0 η :=
    land_state' _ _ η (by rw [length_relT]; norm_num)
  have h4 : Nat.shiftRight (state (relT fstL sndL R S ++ pairT) n 0 η) 13 = state pairT n 0 η :=
    shiftRight_state' _ _ η (length_relT _ _ _ _)
  have r1 : relOf relTable (state (relT P Q fstL sndL) n 0 η) = rel (P.label η, Q.label η) (toPair η) :=
    relOf_state P Q fstL sndL η
  have r2 : relOf relTable (state (relT fstL sndL R S) n 0 η) = rel (toPair η) (R.label η, S.label η) :=
    relOf_state fstL sndL R S η
  simp only [keyP, Nat.add_eq, Nat.mul_eq, h1, h2, h3, h4, r1, r2, ← pairT_iff, Fin.ext_iff]
  have := (rel (P.label η, Q.label η) (toPair η)).isLt
  have := (rel (toPair η) (R.label η, S.label η)).isLt
  have := i.isLt
  have := l.isLt
  omega

/-- The index `17 c + i` of a pair with the entry `c` of the class table and the relation `i` to a fixed pair, from the
bits of `relT ++ layerT`. -/
def keyN (rt pt ct s : ℕ) : ℕ := Nat.add (Nat.mul 17 (classOf pt ct (Nat.shiftRight s 13))) (relOf rt (Nat.land s 8191))

lemma keyN_iff {n : ℕ} {flip : Bool} {ℓ : ℕ} {wds : List ℕ} (hn : flip = true → Even n) (hℓ : ℓ < 2)
    (h4 : numBlocks n ℓ ≤ 4) (ht : tableOk (numBlocks n ℓ) flip wds = true) (hw : wds.Nodup) (P Q : Loc)
    (η : Fin n → Site) (b : Fin wds.length) (i : Fin 17) :
    keyN relTable pairTable (classTable (numBlocks n ℓ) flip wds) (state (relT P Q fstL sndL ++ layerT ℓ) n 0 η) =
      17 * (b + 1) + i ↔
      IsPair (toPair η) ∧ (rel (P.label η, Q.label η) (toPair η) = i ∧ canonWord flip ℓ (toPair η) = wds.get b) := by
  have h1 : Nat.land (state (relT P Q fstL sndL ++ layerT ℓ) n 0 η) 8191 = state (relT P Q fstL sndL) n 0 η :=
    land_state' _ _ η (by rw [length_relT]; norm_num)
  have h2 : Nat.shiftRight (state (relT P Q fstL sndL ++ layerT ℓ) n 0 η) 13 = state (layerT ℓ) n 0 η :=
    shiftRight_state' _ _ η (length_relT _ _ _ _)
  have r1 : relOf relTable (state (relT P Q fstL sndL) n 0 η) = rel (P.label η, Q.label η) (toPair η) :=
    relOf_state P Q fstL sndL η
  have hc := classIdx_spec hn hℓ h4 ht hw (toPair η) b
  rw [← classOf_state] at hc
  simp only [keyN, Nat.add_eq, Nat.mul_eq, h1, h2, r1, Fin.ext_iff]
  have := (rel (P.label η, Q.label η) (toPair η)).isLt
  have := i.isLt
  constructor
  · intro h
    have e1 : classOf pairTable (classTable (numBlocks n ℓ) flip wds) (state (layerT ℓ) n 0 η) = b + 1 := by omega
    exact ⟨(hc.1 e1).1, by omega, (hc.1 e1).2⟩
  · rintro ⟨hp, hr, hcan⟩
    rw [hc.2 ⟨hp, hcan⟩, hr]

/-- The index `256 c₀ + c₁` of a pair with the entries `c₀, c₁` of the class tables of the two layers. -/
def keyC (pt ct₀ ct₁ s : ℕ) : ℕ :=
  Nat.add (Nat.mul 256 (classOf pt ct₀ (Nat.land s 65535))) (classOf pt ct₁ (Nat.shiftRight s 16))

lemma keyC_iff {n : ℕ} {flip : Bool} {wds₀ wds₁ : List ℕ} (hn : flip = true → Even n) (h4₀ : numBlocks n 0 ≤ 4)
    (h4₁ : numBlocks n 1 ≤ 4) (ht₀ : tableOk (numBlocks n 0) flip wds₀ = true)
    (ht₁ : tableOk (numBlocks n 1) flip wds₁ = true) (hw₀ : wds₀.Nodup) (hw₁ : wds₁.Nodup) (hK : wds₁.length < 256)
    (η : Fin n → Site) (a : Fin wds₀.length) (b : Fin wds₁.length) :
    keyC pairTable (classTable (numBlocks n 0) flip wds₀) (classTable (numBlocks n 1) flip wds₁)
      (state (layerT 0 ++ layerT 1) n 0 η) = 256 * (a + 1) + (b + 1) ↔
      IsPair (toPair η) ∧ (canonWord flip 0 (toPair η) = wds₀.get a ∧ canonWord flip 1 (toPair η) = wds₁.get b) := by
  have h1 : Nat.land (state (layerT 0 ++ layerT 1) n 0 η) 65535 = state (layerT 0) n 0 η :=
    land_state' _ _ η (by rw [length_layerT]; norm_num)
  have h2 : Nat.shiftRight (state (layerT 0 ++ layerT 1) n 0 η) 16 = state (layerT 1) n 0 η :=
    shiftRight_state' _ _ η (length_layerT _)
  have hc₀ := classIdx_spec hn (by norm_num) h4₀ ht₀ hw₀ (toPair η) a
  have hc₁ := classIdx_spec hn (by norm_num) h4₁ ht₁ hw₁ (toPair η) b
  rw [← classOf_state] at hc₀ hc₁
  simp only [keyC, Nat.add_eq, Nat.mul_eq, h1, h2]
  have := classOf_le pairTable (classTable (numBlocks n 1) flip wds₁) (state (layerT 1) n 0 η)
  have := b.isLt
  constructor
  · intro h
    have e0 : classOf pairTable (classTable (numBlocks n 0) flip wds₀) (state (layerT 0) n 0 η) = a + 1 := by omega
    have e1 : classOf pairTable (classTable (numBlocks n 1) flip wds₁) (state (layerT 1) n 0 η) = b + 1 := by omega
    exact ⟨(hc₀.1 e0).1, (hc₀.1 e0).2, (hc₁.1 e1).2⟩
  · rintro ⟨hp, h0, h1⟩
    rw [hc₀.2 ⟨hp, h0⟩, hc₁.2 ⟨hp, h1⟩]

/-! ## Fixed pairs -/

/-- The local values of the pair whose labels have the binary digits `v.1` and `v.2`. -/
def siteOf {n : ℕ} (v : ℕ × ℕ) : Fin n → Site := fun k => (fixed v.1 k ((false, false), (false, false)),
  fixed v.2 k ((false, false), (false, false)))

/-- The pair whose labels have the binary digits `v.1` and `v.2`. -/
def lab {n : ℕ} (v : ℕ × ℕ) : LabelPair n := toPair (siteOf v)

/-- The number of pairs with a given relation to `b` and from `r`, as the digits of one number. -/
def countP (m : ℕ) (b r : ℕ × ℕ) : ℕ :=
  force relTable fun rt => total (relT (fixed b.1) (fixed b.2) fstL sndL ++ (relT fstL sndL (fixed r.1) (fixed r.2) ++
    pairT)) m fun s => 25 * keyP rt s

/-- The number of pairs in given classes of the two layers, as the digits of one number. -/
def countC (m : ℕ) (flip : Bool) (wds₀ wds₁ : List ℕ) : ℕ :=
  force pairTable fun pt => force (classTable (numBlocks (m + 1) 0) flip wds₀) fun c₀ =>
    force (classTable (numBlocks (m + 1) 1) flip wds₁) fun c₁ =>
      total (layerT 0 ++ layerT 1) m fun s => 25 * keyC pt c₀ c₁ s

/-- The number of pairs in a given class of the layer `ℓ` and in a given relation to `o`, as the digits of one
number. -/
def countN (m : ℕ) (flip : Bool) (ℓ : ℕ) (wds : List ℕ) (o : ℕ × ℕ) : ℕ :=
  force relTable fun rt => force pairTable fun pt => force (classTable (numBlocks (m + 1) ℓ) flip wds) fun ct =>
    total (relT (fixed o.1) (fixed o.2) fstL sndL ++ layerT ℓ) m fun s => 25 * keyN rt pt ct s

lemma card_rel_rel {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (b r : ℕ × ℕ) (i l : Fin 17) :
    ((pairs (m + 1)).filter fun ω => rel (lab b) ω = i ∧ rel ω (lab r) = l).card =
      digitAt (countP m b r) (289 * 14 + 17 * i + l) := by
  rw [countP, force_eq]
  refine card_pairs hm _ _ _ _ fun η => ?_
  exact (keyP_iff (fixed b.1) (fixed b.2) (fixed r.1) (fixed r.2) η i l).symm

lemma card_class {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) {flip : Bool} {wds₀ wds₁ : List ℕ}
    (hn : flip = true → Even (m + 1)) (h4₀ : numBlocks (m + 1) 0 ≤ 4) (h4₁ : numBlocks (m + 1) 1 ≤ 4)
    (ht₀ : tableOk (numBlocks (m + 1) 0) flip wds₀ = true) (ht₁ : tableOk (numBlocks (m + 1) 1) flip wds₁ = true)
    (hw₀ : wds₀.Nodup) (hw₁ : wds₁.Nodup) (hK : wds₁.length < 256) (a : Fin wds₀.length) (b : Fin wds₁.length) :
    ((pairs (m + 1)).filter fun ω => canonWord flip 0 ω = wds₀.get a ∧ canonWord flip 1 ω = wds₁.get b).card =
      digitAt (countC m flip wds₀ wds₁) (256 * (a + 1) + (b + 1)) := by
  rw [countC, force_eq, force_eq, force_eq]
  refine card_pairs hm _ _ _ _ fun η => ?_
  exact (keyC_iff hn h4₀ h4₁ ht₀ ht₁ hw₀ hw₁ hK η a b).symm

lemma card_rel_class {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) {flip : Bool} {ℓ : ℕ} {wds : List ℕ}
    (hn : flip = true → Even (m + 1)) (hℓ : ℓ < 2) (h4 : numBlocks (m + 1) ℓ ≤ 4)
    (ht : tableOk (numBlocks (m + 1) ℓ) flip wds = true) (hw : wds.Nodup) (o : ℕ × ℕ) (i : Fin 17)
    (b : Fin wds.length) :
    ((pairs (m + 1)).filter fun ω => rel (lab o) ω = i ∧ canonWord flip ℓ ω = wds.get b).card =
      digitAt (countN m flip ℓ wds o) (17 * (b + 1) + i) := by
  rw [countN, force_eq, force_eq, force_eq]
  refine card_pairs hm _ _ _ _ fun η => ?_
  exact (keyN_iff hn hℓ h4 ht hw (fixed o.1) (fixed o.2) η b i).symm

/-! ## Numbers in `ℤ[√5]` -/

/-- The embedding of `ℤ[√5]` into `ℝ`. -/
noncomputable def toR : ℤ√5 →+* ℝ := Zsqrtd.toReal (by norm_num)

lemma toR_apply (x : ℤ√5) : toR x = x.re + x.im * √5 := by
  simp [toR, Zsqrtd.toReal]

lemma sqrt_five_gt : (22360679 / 10 ^ 7 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_five_lt : √5 < 22360680 / 10 ^ 7 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma affine_nonneg {a b : ℝ} (h₀ : 0 ≤ 10 ^ 7 * a + 22360679 * b) (h₁ : 0 ≤ 10 ^ 7 * a + 22360680 * b) :
    0 ≤ a + b * √5 := by
  rcases le_or_gt 0 b with hb | hb
  · nlinarith [mul_le_mul_of_nonneg_left sqrt_five_gt.le hb]
  · nlinarith [mul_le_mul_of_nonpos_left sqrt_five_lt.le hb.le]

lemma affine_pos {a b : ℝ} (h₀ : 0 < 10 ^ 7 * a + 22360679 * b) (h₁ : 0 < 10 ^ 7 * a + 22360680 * b) :
    0 < a + b * √5 := by
  rcases le_or_gt 0 b with hb | hb
  · nlinarith [mul_le_mul_of_nonneg_left sqrt_five_gt.le hb]
  · nlinarith [mul_le_mul_of_nonpos_left sqrt_five_lt.le hb.le]

/-- The test of `0 ≤ x` at two rational bounds of `√5`. -/
def nonnegAt (x : ℤ√5) : Bool :=
  decide (0 ≤ 10 ^ 7 * x.re + 22360679 * x.im) && decide (0 ≤ 10 ^ 7 * x.re + 22360680 * x.im)

/-- The test of `0 < x` at two rational bounds of `√5`. -/
def posAt (x : ℤ√5) : Bool :=
  decide (0 < 10 ^ 7 * x.re + 22360679 * x.im) && decide (0 < 10 ^ 7 * x.re + 22360680 * x.im)

lemma toR_nonneg {x : ℤ√5} (h : nonnegAt x = true) : 0 ≤ toR x := by
  simp only [nonnegAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [toR_apply]
  exact affine_nonneg (by exact_mod_cast h.1) (by exact_mod_cast h.2)

lemma toR_pos {x : ℤ√5} (h : posAt x = true) : 0 < toR x := by
  simp only [posAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [toR_apply]
  exact affine_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

/-- The sum of `f 0, …, f (K - 1)`, computed with a list. -/
def lsum {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) : M := ((List.range K).map f).sum

lemma sum_fin_eq {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) : ∑ b : Fin K, f b = lsum K f := by
  rw [Fin.sum_univ_eq_sum_range f K, lsum]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

lemma toR_lsum (K : ℕ) (f : ℕ → ℤ√5) : toR (lsum K f) = ∑ b : Fin K, toR (f b) := by
  rw [← sum_fin_eq, map_sum]

/-! ## Positivity of a quadratic form over `ℤ[√5]` -/

/-- The integer matrix `q (G + Gᵀ).re + p (G + Gᵀ).im`. -/
def symAt (G : ℕ → ℕ → ℤ√5) (p q : ℤ) (i k : ℕ) : ℤ := q * ((G i k).re + (G k i).re) + p * ((G i k).im + (G k i).im)

lemma quad_nonneg {M : ℕ → ℕ → ℤ} (hM : ∀ i k, M i k = M k i) {cs : List (ℕ × List ℤ)}
    (h : QuadCert.check M 1 1 cs = true) (hl : cs.map Prod.fst = List.range 17) (ν : Fin 17 → ℝ) :
    0 ≤ ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (M i k : ℝ) := by
  have hlen : cs.length = 17 := by simpa using congrArg List.length hl
  have hfst : ∀ j : Fin cs.length, (cs.get j).1 = j.1 := fun j => by
    have h1 := List.getElem_of_eq hl (i := j.1) (by simp)
    simp only [List.getElem_map, List.getElem_range] at h1
    rw [List.get_eq_getElem]
    exact h1
  have h1 := QuadCert.sum_nonneg_of_check (by norm_num) (by norm_num) h (fun i j => hM _ _)
    (fun j => ν (Fin.cast hlen j))
  simp only [Fin.getElem_fin, ← List.get_eq_getElem, hfst] at h1
  set F : Fin 17 → Fin 17 → ℝ := fun i k => ν i * ν k * (M i k : ℝ) with hF
  show 0 ≤ ∑ i : Fin 17, ∑ k : Fin 17, F i k
  have h2 : ∑ i : Fin cs.length, ∑ j : Fin cs.length, F (Fin.cast hlen i) (Fin.cast hlen j) =
      ∑ i : Fin 17, ∑ k : Fin 17, F i k := by
    rw [← (finCongr hlen).sum_comp (fun i => ∑ k, F i k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (finCongr hlen).sum_comp (F (Fin.cast hlen i))
  rw [← h2]
  exact h1

lemma form_nonneg (G : ℕ → ℕ → ℤ√5) {c₀ c₁ : List (ℕ × List ℤ)}
    (h₀ : QuadCert.check (symAt G 22360679 (10 ^ 7)) 1 1 c₀ = true) (hl₀ : c₀.map Prod.fst = List.range 17)
    (h₁ : QuadCert.check (symAt G 22360680 (10 ^ 7)) 1 1 c₁ = true) (hl₁ : c₁.map Prod.fst = List.range 17)
    (ν : Fin 17 → ℝ) : 0 ≤ ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * toR (G i k) := by
  set a := ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * ((G i k).re : ℝ)
  set b := ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * ((G i k).im : ℝ)
  have hsw : ∀ F : ℕ → ℕ → ℝ, ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * F k i =
      ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * F i k := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have key : ∀ p : ℤ, ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * (symAt G p (10 ^ 7) i k : ℝ) =
      2 * (10 ^ 7 * a + p * b) := fun p => by
    have e1 := hsw fun i k => ((G i k).re : ℝ)
    have e2 := hsw fun i k => ((G i k).im : ℝ)
    have e3 : ∀ i k : Fin 17, ν i * ν k * (symAt G p (10 ^ 7) i k : ℝ) = 10 ^ 7 * (ν i * ν k * (G i k).re) +
        10 ^ 7 * (ν i * ν k * (G k i).re) + p * (ν i * ν k * (G i k).im) + p * (ν i * ν k * (G k i).im) :=
      fun i k => by simp only [symAt]; push_cast; ring
    simp only [e3, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1, e2]
    ring
  have q₀ := quad_nonneg (fun i k => by simp only [symAt]; ring) h₀ hl₀ ν
  have q₁ := quad_nonneg (fun i k => by simp only [symAt]; ring) h₁ hl₁ ν
  rw [key] at q₀ q₁
  have e : ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k * toR (G i k) = a + b * √5 := by
    simp only [toR_apply, a, b, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact affine_nonneg (by push_cast at q₀; linarith) (by push_cast at q₁; linarith)

/-! ## Raw data of a layer -/

lemma digOfBits_enc : ∀ a b c d : Bool, digOfBits (enc [a, b, c, d]) = digOf a b c d := by decide

lemma digOfBits_state {n : ℕ} (ℓ b : ℕ) (η : Fin n → Site) :
    digOfBits (state (blkT ℓ b) n 0 η) = blockDigit ℓ b (toPair η) := by
  rw [← digOf_eq]
  exact digOfBits_enc _ _ _ _

lemma blockIdx_lt_four {n ℓ : ℕ} (h4 : numBlocks n ℓ ≤ 4) (k : Fin n) : blockIdx ℓ k < 4 := by
  have := k.isLt
  simp only [blockIdx, numBlocks] at h4 ⊢
  omega

/-- One of the labels of a pair with the block digits `ds` lies on a single block. -/
def forbOk (ds : ℕ → ℕ) : Bool :=
  (List.range 4).any (fun b₀ => (List.range 4).all fun b => Nat.beq b b₀ || Nat.ble (ds b) 1) ||
    (List.range 4).any (fun b₀ => (List.range 4).all fun b => Nat.beq b b₀ || Nat.beq (ds b) 0 || Nat.beq (ds b) 2)

lemma res_ne_zero {n ℓ : ℕ} {p : PauliLabel n} {k : Fin n} (hk : p k ≠ 0) : res ℓ (blockIdx ℓ k) p ≠ 0 :=
  fun h0 => hk (by simpa [res] using congrFun h0 k)

lemma blockDigit_fst {n ℓ b : ℕ} {ω : LabelPair n} (h : res ℓ b ω.1 ≠ 0) : 2 ≤ blockDigit ℓ b ω := by
  rw [blockDigit_eq]
  split_ifs <;> simp_all

lemma blockDigit_snd {n ℓ b : ℕ} {ω : LabelPair n} (h : res ℓ b ω.2 ≠ 0) :
    blockDigit ℓ b ω ≠ 0 ∧ blockDigit ℓ b ω ≠ 2 := by
  rw [blockDigit_eq]
  split_ifs <;> simp_all

lemma onBlock_of_forbOk {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ < 2) (h4 : numBlocks n ℓ ≤ 4) (ω : LabelPair n)
    (h : forbOk (fun b => blockDigit ℓ b ω) = true) : OnBlock ℓ ω.1 ∨ OnBlock ℓ ω.2 := by
  simp only [forbOk, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.ble_eq] at h
  rcases h with ⟨b₀, -, hb⟩ | ⟨b₀, -, hb⟩
  · left
    rw [onBlock_iff hn hℓ]
    refine ⟨b₀, fun k hk => ?_⟩
    by_contra hne
    have h1 := (hb _ (blockIdx_lt_four h4 k)).resolve_left hne
    have h2 := blockDigit_fst (res_ne_zero (ℓ := ℓ) hk)
    omega
  · right
    rw [onBlock_iff hn hℓ]
    refine ⟨b₀, fun k hk => ?_⟩
    by_contra hne
    have h2 := blockDigit_snd (res_ne_zero (ℓ := ℓ) hk)
    rcases hb _ (blockIdx_lt_four h4 k) with (h1 | h1) | h1
    · exact hne h1
    · exact h2.1 h1
    · exact h2.2 h1

/-- The raw data of one layer: the canonical words of the classes, their sizes, a pair in each class, the vectors
`z` and `x` (times a common denominator) and the vectors `W a i = ∑ b, N a i b * z b`. -/
structure LayerRaw where
  /-- the canonical words -/
  wd : List ℕ
  /-- the sizes of the classes -/
  sz : List ℕ
  /-- the binary digits of the labels of a pair in each class -/
  ors : List (ℕ × ℕ)
  /-- the vector `z` -/
  Z : List (ℤ√5)
  /-- the vector `x` -/
  X : List (ℤ√5)
  /-- the vectors `W a` -/
  W : List (List (ℤ√5))

namespace LayerRaw

variable (L : LayerRaw)

/-- The size of the class `a`. -/
def szf (a : ℕ) : ℕ := L.sz.getD a 0

/-- The digits of the pair in the class `a`. -/
def orf (a : ℕ) : ℕ × ℕ := L.ors.getD a (0, 0)

/-- The entry `a` of `Z`. -/
def Zf (a : ℕ) : ℤ√5 := L.Z.getD a 0

/-- The entry `a` of `X`. -/
def Xf (a : ℕ) : ℤ√5 := L.X.getD a 0

/-- The entry `i` of `W a`. -/
def Wf (a i : ℕ) : ℤ√5 := (L.W.getD a []).getD i 0

/-- The pair given for the class `a` lies in the class `a`. -/
def orepOk (m : ℕ) (flip : Bool) (ℓ : ℕ) : Bool :=
  force pairTable fun pt => force (classTable (numBlocks (m + 1) ℓ) flip L.wd) fun ct =>
    (List.range L.wd.length).all fun a =>
      Nat.beq (classOf pt ct (state (layerT ℓ) (m + 1) 0 (siteOf (L.orf a)))) (a + 1)

/-- Where `x` does not vanish, one label of the given pair lies on a single block. -/
def forbCheck (m ℓ : ℕ) : Bool :=
  (List.range L.wd.length).all fun a => decide (L.Xf a = 0) ||
    forbOk fun b => digOfBits (state (blkT ℓ b) (m + 1) 0 (siteOf (L.orf a)))

/-- The vector `W a` agrees with the counts `T`. -/
def wcheck (a T : ℕ) : Bool :=
  (List.range 17).all fun i =>
    decide (lsum L.wd.length (fun b => (digitAt T (17 * (b + 1) + i) : ℤ√5) * L.Zf b) = L.Wf a i)

variable {L}

lemma orep_spec {m : ℕ} {flip : Bool} {ℓ : ℕ} (hn : flip = true → Even (m + 1)) (hℓ : ℓ < 2)
    (h4 : numBlocks (m + 1) ℓ ≤ 4) (ht : tableOk (numBlocks (m + 1) ℓ) flip L.wd = true) (hw : L.wd.Nodup)
    (ho : L.orepOk m flip ℓ = true) (a : Fin L.wd.length) :
    IsPair (lab (n := m + 1) (L.orf a)) ∧ canonWord flip ℓ (lab (n := m + 1) (L.orf a)) = L.wd.get a := by
  simp only [orepOk, force_eq, List.all_eq_true, List.mem_range, Nat.beq_eq] at ho
  have h := ho a a.isLt
  rw [classOf_state] at h
  exact (classIdx_spec hn hℓ h4 ht hw _ a).1 h

/-- The layer data defined by the raw data. -/
noncomputable def toData (L : LayerRaw) (m : ℕ) (flip : Bool) (ℓ D : ℕ) (hm : 16 ^ (m + 1) < 2 ^ 25)
    (hn : flip = true → Even (m + 1)) (hℓ : ℓ < 2) (h4 : numBlocks (m + 1) ℓ ≤ 4)
    (ht : tableOk (numBlocks (m + 1) ℓ) flip L.wd = true) (hw : L.wd.Nodup) (ho : L.orepOk m flip ℓ = true)
    (hf : L.forbCheck m ℓ = true) : LayerData (m + 1) flip ℓ where
  K := L.wd.length
  wd a := L.wd.get a
  wd_injective := List.nodup_iff_injective_get.1 hw
  size a := L.szf a
  orep a := lab (L.orf a)
  orep_isPair a := (orep_spec hn hℓ h4 ht hw ho a).1
  orep_wd a := (orep_spec hn hℓ h4 ht hw ho a).2
  z a := toR (L.Zf a) / D
  x a := toR (L.Xf a) / D
  forb a ha := by
    have hx : L.Xf a ≠ 0 := fun h => ha (by rw [h, map_zero, zero_div])
    simp only [forbCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hf
    have h := (hf a a.isLt).resolve_left hx
    simp only [digOfBits_state] at h
    exact onBlock_of_forbOk (by omega) hℓ h4 _ h
  N a i b := digitAt (countN m flip ℓ L.wd (L.orf a)) (17 * (b + 1) + i)
  N_spec a _ i b := card_rel_class hm hn hℓ h4 ht hw (L.orf a) i b

lemma coef_toData {m : ℕ} {flip : Bool} {ℓ D : ℕ} {hm : 16 ^ (m + 1) < 2 ^ 25} {hn : flip = true → Even (m + 1)}
    {hℓ : ℓ < 2} {h4 : numBlocks (m + 1) ℓ ≤ 4} {ht : tableOk (numBlocks (m + 1) ℓ) flip L.wd = true}
    {hw : L.wd.Nodup} {ho : L.orepOk m flip ℓ = true} {hf : L.forbCheck m ℓ = true}
    (hW : ∀ a < L.wd.length, L.Xf a ≠ 0 → L.wcheck a (countN m flip ℓ L.wd (L.orf a)) = true) (i : Fin 17) :
    (L.toData m flip ℓ D hm hn hℓ h4 ht hw ho hf).coef i =
      toR (lsum L.wd.length fun a => (L.szf a : ℤ√5) * L.Xf a * L.Wf a i) / D ^ 2 := by
  rw [LayerData.coef, toR_lsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [toData]
  by_cases hx : L.Xf a = 0
  · simp [hx]
  · have h := hW a a.isLt hx
    simp only [wcheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have h' := congrArg toR (h i i.isLt)
    rw [toR_lsum] at h'
    simp only [map_mul, map_natCast] at h' ⊢
    rw [← h', Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring

end LayerRaw

/-! ## Raw data of a certificate -/

/-- The raw data of a pair certificate. All numbers are integers, natural numbers or elements of `ℤ[√5]`. -/
structure Raw where
  /-- whether the words are taken up to reversal -/
  flip : Bool
  /-- the common denominator of `z` and `x` -/
  D : ℕ
  /-- the digits of the fixed pair -/
  base : ℕ × ℕ
  /-- the digits of a pair in each relation to `base` -/
  reps : List (ℕ × ℕ)
  /-- the numbers of pairs in the relations to `base` -/
  s : List ℕ
  /-- the structure constants: the entry `l` of the list `i` of the list `k` is `p i k l` -/
  pT : List (List (List ℕ))
  /-- the layer `0` -/
  L₀ : LayerRaw
  /-- the layer `1` -/
  L₁ : LayerRaw
  /-- the numbers of pairs in two classes -/
  C : List (List ℕ)
  /-- `D ^ 2 y` -/
  Yr : List (ℤ√5)
  /-- `b * s` up to the factor `τ` -/
  BB : List (ℤ√5)
  /-- the matrix `GG` of the form, as a table -/
  G : List (List (ℤ√5))
  /-- a common multiple of the `s i` -/
  den : ℕ
  /-- the weight of the relation `8` -/
  c₈ : ℕ
  /-- the weight of the relation `9` -/
  c₉ : ℕ
  /-- the weight of the relation `11` -/
  c₁₁ : ℕ
  /-- the weight of the relation `7` -/
  k₇ : ℕ
  /-- the lower bound of the pair defect -/
  r : ℕ
  /-- `q α` -/
  A : ℤ√5
  /-- `q β` -/
  B : ℤ√5
  /-- the denominator of `α` and `β` -/
  q : ℕ
  /-- a certificate for the form at the lower bound of `√5` -/
  cert₀ : List (ℕ × List ℤ)
  /-- a certificate for the form at the upper bound of `√5` -/
  cert₁ : List (ℕ × List ℤ)

namespace Raw

variable (R : Raw)

/-- The pair in the relation `k`. -/
def repf (k : ℕ) : ℕ × ℕ := R.reps.getD k (0, 0)

/-- The entry `i` of `s`. -/
def sf (i : ℕ) : ℕ := R.s.getD i 0

/-- The structure constant `p i k l`. -/
def pf (i k l : ℕ) : ℕ := ((R.pT.getD k []).getD i []).getD l 0

/-- The entry `C a b`. -/
def Cf (a b : ℕ) : ℕ := (R.C.getD a []).getD b 0

/-- The entry `i` of `Yr`. -/
def Yrf (i : ℕ) : ℤ√5 := R.Yr.getD i 0

/-- The entry `i` of `BB`. -/
def BBf (i : ℕ) : ℤ√5 := R.BB.getD i 0

/-- The number of ordered pairs. -/
def M : ℕ := lsum 17 R.sf

/-- `D ^ 2 M wt`. -/
def Wt : ℤ√5 := -2 * lsum 17 R.Yrf

/-- Eight times the corrections of the relations, without the factor `wt`. -/
def corr (i : ℕ) : ℤ := (if i = 8 then 8 * R.c₈ else 0) - (if i = 16 then R.c₈ else 0) + (if i = 9 then 8 * R.c₉ else 0)
  + (if i = 11 then 8 * R.c₁₁ else 0) - (if i = 7 then 8 * R.k₇ else 0)

/-- `8 D ^ 2 M Y`. -/
def YY (i : ℕ) : ℤ√5 := ((8 * R.M : ℕ) : ℤ√5) * R.Yrf i + R.Wt * (R.corr i : ℤ√5)

/-- `den` times the matrix of the form. -/
def GG (i k : ℕ) : ℤ√5 := lsum 17 fun l => ((R.sf k * R.pf i k l * (R.den / R.sf l) : ℕ) : ℤ√5) * R.BBf l

/-- The entry `G i k`. -/
def Gf (i k : ℕ) : ℤ√5 := (R.G.getD i []).getD k 0

/-- The table `G` is the matrix `GG`. -/
def gOk : Bool := (List.range 17).all fun i => (List.range 17).all fun k => decide (R.Gf i k = R.GG i k)

/-- The pairs `base` and `rep k` are pairs, and `rep k` is in the relation `k` to `base`. -/
def repOk (m : ℕ) : Bool :=
  force relTable fun rt => Nat.beq (state pairT (m + 1) 0 (siteOf R.base)) 14 && (List.range 17).all fun k =>
    Nat.beq (state pairT (m + 1) 0 (siteOf (R.repf k))) 14 &&
      Nat.beq (relOf rt (state (relT (fixed R.base.1) (fixed R.base.2) fstL sndL) (m + 1) 0 (siteOf (R.repf k)))) k

/-- The numbers `s i` are the row sums of `p · 0 ·`, they are positive and divide `den`. -/
def sOk : Bool :=
  (List.range 17).all fun i => Nat.beq (R.sf i) (lsum 17 (R.pf i 0)) && Nat.blt 0 (R.sf i) && Nat.beq (R.den % R.sf i) 0

/-- Positivity of some numbers. -/
def posOk : Bool :=
  Nat.blt 0 R.den && Nat.blt 0 R.D && Nat.blt 0 R.q && Nat.blt 0 R.r && Nat.blt R.r R.M && Nat.blt R.L₁.wd.length 256

/-- The sizes of the classes are the row and column sums of `C`. -/
def sizeOk : Bool :=
  ((List.range R.L₀.wd.length).all fun a => Nat.beq (R.L₀.szf a) (lsum R.L₁.wd.length (R.Cf a))) &&
  ((List.range R.L₁.wd.length).all fun b => Nat.beq (R.L₁.szf b) (lsum R.L₀.wd.length fun a => R.Cf a b)) &&
  Nat.beq (lsum R.L₀.wd.length fun a => lsum R.L₁.wd.length (R.Cf a)) R.M

/-- The equations of the averages. -/
def avgOk : Bool :=
  ((List.range R.L₀.wd.length).all fun a => decide ((R.A * R.L₀.Zf a - R.q * R.L₀.Xf a) * R.L₀.szf a =
    R.q * lsum R.L₁.wd.length fun b => (R.Cf a b : ℤ√5) * R.L₁.Zf b)) &&
  ((List.range R.L₁.wd.length).all fun b => decide ((R.B * R.L₁.Zf b - R.q * R.L₁.Xf b) * R.L₁.szf b =
    R.q * lsum R.L₀.wd.length fun a => (R.Cf a b : ℤ√5) * R.L₀.Zf a))

/-- The sum of `z` over all pairs. -/
def zsum : ℤ√5 := lsum R.L₀.wd.length (fun a => (R.L₀.szf a : ℤ√5) * R.L₀.Zf a) +
  lsum R.L₁.wd.length (fun b => (R.L₁.szf b : ℤ√5) * R.L₁.Zf b)

/-- The vector `y`, the signs and the vector `b`. -/
def yOk : Bool :=
  ((List.range 17).all fun i => decide (R.Yrf i =
    lsum R.L₀.wd.length (fun a => (R.L₀.szf a : ℤ√5) * R.L₀.Xf a * R.L₀.Wf a i) +
    lsum R.L₁.wd.length (fun a => (R.L₁.szf a : ℤ√5) * R.L₁.Xf a * R.L₁.Wf a i))) &&
  (posAt R.zsum || posAt (-R.zsum)) && nonnegAt R.Wt && nonnegAt (-lsum 17 R.YY) &&
  ((List.range 17).all fun i => decide (R.BBf i = -(((R.M : ℤ) - R.r : ℤ) : ℤ√5) * R.YY i -
    (if i = 16 then (R.r : ℤ√5) * lsum 17 R.YY else 0)))

/-- The certificates of positivity. -/
def quadOk : Bool :=
  QuadCert.check (symAt R.Gf 22360679 (10 ^ 7)) 1 1 R.cert₀ && decide (R.cert₀.map Prod.fst = List.range 17) &&
  QuadCert.check (symAt R.Gf 22360680 (10 ^ 7)) 1 1 R.cert₁ && decide (R.cert₁.map Prod.fst = List.range 17)

/-- The structure constants with the second index `k` agree with the counts `T`. -/
def pcheck (k T : ℕ) : Bool :=
  (List.range 17).all fun i => (List.range 17).all fun l => Nat.beq (digitAt T (289 * 14 + 17 * i + l)) (R.pf i k l)

/-- The table `C` agrees with the counts `T`. -/
def Ccheck (T : ℕ) : Bool :=
  (List.range R.L₀.wd.length).all fun a => (List.range R.L₁.wd.length).all fun b =>
    Nat.beq (digitAt T (256 * (a + 1) + (b + 1))) (R.Cf a b)

end Raw

namespace Raw

variable {R : Raw}

lemma sOk_spec (h : R.sOk = true) {i : ℕ} (hi : i < 17) :
    R.sf i = lsum 17 (R.pf i 0) ∧ 0 < R.sf i ∧ R.den % R.sf i = 0 := by
  simp only [sOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  exact ⟨(h i hi).1.1, (h i hi).1.2, (h i hi).2⟩

lemma posOk_spec (h : R.posOk = true) :
    0 < R.den ∧ 0 < R.D ∧ 0 < R.q ∧ 0 < R.r ∧ R.r < R.M ∧ R.L₁.wd.length < 256 := by
  simp only [posOk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma M_pos (h : R.posOk = true) : (0 : ℝ) < R.M := by
  have := (posOk_spec h).2.2.2.2.1
  have : 0 < R.M := by omega
  exact_mod_cast this

lemma D_pos (h : R.posOk = true) : (0 : ℝ) < R.D := by
  exact_mod_cast (posOk_spec h).2.1

lemma card_p {m : ℕ} (hm : 16 ^ (m + 1) < 2 ^ 25) (hp : ∀ k < 17, R.pcheck k (countP m R.base (R.repf k)) = true)
    (i k l : Fin 17) :
    ((pairs (m + 1)).filter fun ω => rel (lab R.base) ω = i ∧ rel ω (lab (R.repf k)) = l).card = R.pf i k l := by
  rw [card_rel_rel hm]
  have h := hp k k.isLt
  simp only [pcheck, List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  exact h i i.isLt l l.isLt

lemma M_eq : (R.M : ℝ) = ∑ i : Fin 17, (R.sf i : ℝ) := by
  rw [M, ← sum_fin_eq, Nat.cast_sum]

lemma corr_eq (i : Fin 17) : ((R.corr i : ℤ) : ℝ) = 8 * ((if i = 8 then (R.c₈ : ℝ) else 0) -
    (if i = 16 then (R.c₈ : ℝ) / 8 else 0) + (if i = 9 then (R.c₉ : ℝ) else 0) + (if i = 11 then (R.c₁₁ : ℝ) else 0) -
    (if i = 7 then (R.k₇ : ℝ) else 0)) := by
  fin_cases i <;> simp [corr]
  ring

lemma avg_aux {K' : ℕ} {Aα : ℤ√5} {α : ℝ} (hα : α = toR Aα / R.q) (hpos : R.posOk = true)
    {Z X : ℕ → ℤ√5} {sz : ℕ → ℕ} {Z' : ℕ → ℤ√5} {c : ℕ → ℕ} {a : ℕ}
    (h : (Aα * Z a - R.q * X a) * sz a = R.q * lsum K' fun b => (c b : ℤ√5) * Z' b) :
    (α * (toR (Z a) / R.D) - toR (X a) / R.D) * (sz a : ℝ) = ∑ b : Fin K', (c b : ℝ) * (toR (Z' b) / R.D) := by
  have h' := congrArg toR h
  simp only [map_mul, map_sub, map_natCast, toR_lsum] at h'
  have hD' : (R.D : ℝ) ≠ 0 := (D_pos hpos).ne'
  have hq' : (R.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (posOk_spec hpos).2.2.1.ne'
  have e : ∑ b : Fin K', (c b : ℝ) * (toR (Z' b) / R.D) = (∑ b : Fin K', (c b : ℝ) * toR (Z' b)) / R.D := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e, hα]
  rw [eq_div_iff hD', ← mul_right_inj' hq', ← h']
  field_simp

lemma sum_z_aux (hpos : R.posOk = true) (hy : R.yOk = true) :
    ∑ a : Fin R.L₀.wd.length, (R.L₀.szf a : ℝ) * (toR (R.L₀.Zf a) / R.D) +
      ∑ b : Fin R.L₁.wd.length, (R.L₁.szf b : ℝ) * (toR (R.L₁.Zf b) / R.D) ≠ 0 := by
  simp only [yOk, Bool.and_eq_true, Bool.or_eq_true] at hy
  have hz : toR R.zsum ≠ 0 := by
    rcases hy.1.1.1.2 with h | h
    · exact (toR_pos h).ne'
    · have := toR_pos h
      rw [map_neg] at this
      exact (neg_pos.1 this).ne
  have hD' : (R.D : ℝ) ≠ 0 := (D_pos hpos).ne'
  intro h0
  apply hz
  have e : toR R.zsum = R.D * (∑ a : Fin R.L₀.wd.length, (R.L₀.szf a : ℝ) * (toR (R.L₀.Zf a) / R.D) +
      ∑ b : Fin R.L₁.wd.length, (R.L₁.szf b : ℝ) * (toR (R.L₁.Zf b) / R.D)) := by
    simp only [zsum, map_add, toR_lsum, map_mul, map_natCast, mul_add, Finset.mul_sum]
    congr 1
    all_goals exact Finset.sum_congr rfl fun a _ => by field_simp
  rw [e, h0, mul_zero]

lemma Y_alg {Y y w D M c : ℝ} (hD : D ≠ 0) (hM : M ≠ 0) (h : Y = 8 * M * y + w * (8 * c)) :
    Y / (8 * D ^ 2 * M) = y / D ^ 2 + w / (D ^ 2 * M) * c := by
  rw [h]
  field_simp

lemma Y_aux {κ₇ : ℝ} (hκ : κ₇ = R.k₇) (hpos : R.posOk = true) (i : Fin 17) :
    toR (R.YY i) / (8 * R.D ^ 2 * R.M) = toR (R.Yrf i) / R.D ^ 2 + toR R.Wt / (R.D ^ 2 * R.M) *
      ((if i = 8 then (R.c₈ : ℝ) else 0) - (if i = 16 then (R.c₈ : ℝ) / 8 else 0) + (if i = 9 then (R.c₉ : ℝ) else 0)
        + (if i = 11 then (R.c₁₁ : ℝ) else 0) - (if i = 7 then κ₇ else 0)) := by
  rw [hκ]
  refine Y_alg (D_pos hpos).ne' (M_pos hpos).ne' ?_
  rw [← corr_eq, YY, map_add, map_mul, map_mul, map_natCast, map_intCast]
  push_cast
  ring

lemma lam_aux (hpos : R.posOk = true) (hy : R.yOk = true) :
    ∑ i : Fin 17, toR (R.YY i) / (8 * R.D ^ 2 * R.M) ≤ 0 := by
  simp only [yOk, Bool.and_eq_true] at hy
  have h := toR_nonneg hy.1.2
  rw [map_neg, toR_lsum, neg_nonneg] at h
  rw [← Finset.sum_div]
  exact div_nonpos_iff.2 (Or.inr ⟨h, (mul_pos (mul_pos (by norm_num) (pow_pos (D_pos hpos) 2)) (M_pos hpos)).le⟩)

lemma b_alg {B Y S E M r : ℝ} (hE : E ≠ 0) (h : B = -(M - r) * Y - r * S) :
    B = E * (-(M - r) * (Y / E) - r * (S / E)) := by
  rw [h]
  field_simp

lemma b_alg' {B Y E M r : ℝ} (hE : E ≠ 0) (h : B = -(M - r) * Y) : B = E * (-(M - r) * (Y / E) - 0) := by
  rw [h, sub_zero]
  field_simp

lemma b_aux {r : ℝ} (hr : r = R.r) (hs : R.sOk = true) (hpos : R.posOk = true) (hy : R.yOk = true) (i : Fin 17) :
    toR (R.BBf i) / R.sf i * R.sf i = 8 * R.D ^ 2 * R.M * (-((∑ j : Fin 17, (R.sf j : ℝ)) - r) *
      (toR (R.YY i) / (8 * R.D ^ 2 * R.M)) -
      (if i = 16 then r * ∑ j : Fin 17, toR (R.YY j) / (8 * R.D ^ 2 * R.M) else 0)) := by
  have hE : (8 * (R.D : ℝ) ^ 2 * R.M) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) (pow_pos (D_pos hpos) 2)) (M_pos hpos)).ne'
  have hs' : (R.sf i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sOk_spec hs i.isLt).2.1.ne'
  simp only [yOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hy
  have hb := congrArg toR (hy.2 i i.isLt)
  rw [div_mul_cancel₀ _ hs', ← M_eq, ← Finset.sum_div, ← toR_lsum, hr]
  by_cases h16 : i = 16
  · rw [ite_eq_left h16]
    refine b_alg hE ?_
    rw [hb, ite_eq_left (show (i : ℕ) = 16 by rw [h16]; rfl)]
    simp only [map_sub, map_mul, map_neg, map_intCast, map_natCast]
    push_cast
    ring
  · rw [ite_eq_right h16]
    refine b_alg' hE ?_
    rw [hb, ite_eq_right (show (i : ℕ) ≠ 16 from fun h => h16 (Fin.ext h))]
    simp only [map_mul, map_neg, map_intCast, sub_zero]
    push_cast
    ring

lemma pos_aux (hs : R.sOk = true) (hpos : R.posOk = true) (hg : R.gOk = true) (hquad : R.quadOk = true)
    (ν : Fin 17 → ℝ) :
    0 ≤ ∑ i : Fin 17, ∑ k : Fin 17, ν i * ν k *
      ((R.sf k : ℝ) * ∑ l : Fin 17, toR (R.BBf l) / R.sf l * (R.pf i k l : ℝ)) := by
  simp only [quadOk, Bool.and_eq_true, decide_eq_true_eq] at hquad
  have h := form_nonneg R.Gf hquad.1.1.1 hquad.1.1.2 hquad.1.2 hquad.2 ν
  simp only [gOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg
  have hG : ∀ i k : Fin 17, R.Gf i k = R.GG i k := fun i k => hg i i.isLt k k.isLt
  simp only [hG] at h
  have hden := (posOk_spec hpos).1
  have hden' : (R.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hden.ne'
  have e : ∀ i k : Fin 17, ν i * ν k * ((R.sf k : ℝ) * ∑ l : Fin 17, toR (R.BBf l) / R.sf l * (R.pf i k l : ℝ)) =
      ν i * ν k * toR (R.GG i k) / R.den := by
    intro i k
    rw [GG, toR_lsum, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨-, hsl, hdl⟩ := sOk_spec hs l.isLt
    have hsl' : (R.sf l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hsl.ne'
    simp only [map_mul, map_natCast, Nat.cast_mul]
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hdl) hsl']
    field_simp
  simp only [e, ← Finset.sum_div]
  exact div_nonneg h (Nat.cast_nonneg _)

variable (R) in
/-- The pair certificate defined by raw data that pass all checks. -/
noncomputable def cert (m : ℕ) {α β r κ₇ : ℝ} (hm : 16 ^ (m + 1) < 2 ^ 25)
    (hflip : R.flip = true → Even (m + 1)) (h4₀ : numBlocks (m + 1) 0 ≤ 4) (h4₁ : numBlocks (m + 1) 1 ≤ 4)
    (hα : α = toR R.A / R.q) (hβ : β = toR R.B / R.q) (hr : r = R.r) (hκ : κ₇ = R.k₇)
    (ht₀ : tableOk (numBlocks (m + 1) 0) R.flip R.L₀.wd = true)
    (ht₁ : tableOk (numBlocks (m + 1) 1) R.flip R.L₁.wd = true) (hw₀ : R.L₀.wd.Nodup) (hw₁ : R.L₁.wd.Nodup)
    (ho₀ : R.L₀.orepOk m R.flip 0 = true) (ho₁ : R.L₁.orepOk m R.flip 1 = true)
    (hf₀ : R.L₀.forbCheck m 0 = true) (hf₁ : R.L₁.forbCheck m 1 = true)
    (hrep : R.repOk m = true) (hs : R.sOk = true) (hpos : R.posOk = true) (hsize : R.sizeOk = true)
    (havg : R.avgOk = true) (hy : R.yOk = true) (hg : R.gOk = true) (hquad : R.quadOk = true)
    (hp : ∀ k < 17, R.pcheck k (countP m R.base (R.repf k)) = true)
    (hC : R.Ccheck (countC m R.flip R.L₀.wd R.L₁.wd) = true)
    (hW₀ : ∀ a < R.L₀.wd.length, R.L₀.Xf a ≠ 0 → R.L₀.wcheck a (countN m R.flip 0 R.L₀.wd (R.L₀.orf a)) = true)
    (hW₁ : ∀ a < R.L₁.wd.length, R.L₁.Xf a ≠ 0 → R.L₁.wcheck a (countN m R.flip 1 R.L₁.wd (R.L₁.orf a)) = true) :
    PairCertificate (m + 1) α β r κ₇ where
  base := lab R.base
  rep k := lab (R.repf k)
  base_isPair := by
    simp only [repOk, force_eq, Bool.and_eq_true, Nat.beq_eq] at hrep
    exact (pairT_iff _).1 hrep.1
  rep_isPair k := by
    simp only [repOk, force_eq, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hrep
    exact (pairT_iff _).1 (hrep.2 k k.isLt).1
  rel_rep k := by
    simp only [repOk, force_eq, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hrep
    have h := relOf_state (fixed R.base.1) (fixed R.base.2) fstL sndL (siteOf (n := m + 1) (R.repf k))
    exact Fin.ext (h.symm.trans (hrep.2 k k.isLt).2)
  s i := R.sf i
  s_spec i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ω => rel ω (lab (n := m + 1) (R.repf 0))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [Finset.filter_filter]
    have h := fun l : Fin 17 => card_p hm hp i 0 l
    simp only [Fin.val_zero] at h
    rw [Finset.sum_congr rfl fun l _ => h l, (sOk_spec hs i.isLt).1, ← sum_fin_eq]
  p i k l := R.pf i k l
  p_spec i k l := card_p hm hp i k l
  flip := R.flip
  even_of_flip := hflip
  L₀ := R.L₀.toData m R.flip 0 R.D hm hflip (by norm_num) h4₀ ht₀ hw₀ ho₀ hf₀
  L₁ := R.L₁.toData m R.flip 1 R.D hm hflip (by norm_num) h4₁ ht₁ hw₁ ho₁ hf₁
  C a b := R.Cf a b
  C_spec a b := by
    simp only [Ccheck, List.all_eq_true, List.mem_range, Nat.beq_eq] at hC
    exact (card_class hm hflip h4₀ h4₁ ht₀ ht₁ hw₀ hw₁ (posOk_spec hpos).2.2.2.2.2 a b).trans
      (hC a a.isLt b b.isLt)
  sum_C := by
    simp only [sizeOk, Bool.and_eq_true, Nat.beq_eq] at hsize
    have h := hsize.2
    simp only [M, ← sum_fin_eq] at h
    exact h
  size₀ a := by
    simp only [sizeOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hsize
    have h := hsize.1.1 a a.isLt
    simp only [← sum_fin_eq] at h
    exact h
  size₁ b := by
    simp only [sizeOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range] at hsize
    have h := hsize.1.2 b b.isLt
    simp only [← sum_fin_eq] at h
    exact h
  avg₀ a := by
    simp only [avgOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at havg
    have h := avg_aux hα hpos (havg.1 a a.isLt)
    exact h
  avg₁ b := by
    simp only [avgOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at havg
    have h := avg_aux hβ hpos (havg.2 b b.isLt)
    exact h
  sum_z := by
    have h := sum_z_aux hpos hy
    exact h
  y i := toR (R.Yrf i) / R.D ^ 2
  y_eq i := by
    rw [LayerRaw.coef_toData hW₀, LayerRaw.coef_toData hW₁]
    simp only [yOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hy
    rw [hy.1.1.1.1 i i.isLt, map_add, add_div]
  Y i := toR (R.YY i) / (8 * R.D ^ 2 * R.M)
  wt := toR R.Wt / (R.D ^ 2 * R.M)
  c₈ := R.c₈
  c₉ := R.c₉
  c₁₁ := R.c₁₁
  wt_nonneg := by
    simp only [yOk, Bool.and_eq_true] at hy
    exact div_nonneg (toR_nonneg hy.1.1.2) (mul_pos (pow_pos (D_pos hpos) 2) (M_pos hpos)).le
  c₈_nonneg := Nat.cast_nonneg _
  c₉_nonneg := Nat.cast_nonneg _
  c₁₁_nonneg := Nat.cast_nonneg _
  Y_eq i := by
    have h := Y_aux hκ hpos i
    exact h
  lam := ∑ i : Fin 17, toR (R.YY i) / (8 * R.D ^ 2 * R.M)
  lam_eq := rfl
  lam_nonpos := lam_aux hpos hy
  r_pos := by
    rw [hr]
    exact_mod_cast (posOk_spec hpos).2.2.2.1
  r_lt := by
    rw [hr, ← M_eq]
    exact_mod_cast (posOk_spec hpos).2.2.2.2.1
  b i := toR (R.BBf i) / R.sf i
  τ := 8 * R.D ^ 2 * R.M
  τ_pos := mul_pos (mul_pos (by norm_num) (pow_pos (D_pos hpos) 2)) (M_pos hpos)
  b_eq i := by
    have h := b_aux hr hs hpos hy i
    exact h
  pos ν := by
    have h := pos_aux hs hpos hg hquad ν
    exact h

end Raw

end PathGap.Qubit.PairCount

end
