import Mathlib

/-!
# Order five: tables and an evaluator for the walk on pairs of permutations

The 120 permutations of five points are numbered in lexicographic order. This file contains their tables, packed into
natural numbers, and an evaluator, written for reduction in the Lean kernel, of the powers of the map

`next x r a = ∑ p, F (r⁻¹, p) x (p, r⁻¹ a)`  modulo `2 ^ 170`

on functions `x` of two permutations, where `F` is the integer matrix `fIx - 5616`. A function `x` is stored as the list
of the 120 numbers `∑ b, x p b * 2 ^ (200 b)`, so that one step costs `120²` multiplications of long numbers and `120²`
digit extractions.

* `mulIx`, `invIx`, `cls`, `conjIx`, `fIx`: product, inverse, conjugacy class, a conjugator to the class
  representative, and the matrix `F` shifted by `5616`;
* `run n cs`: the evaluator; `run_eq`: `run n cs` lists the entries `(c, 0)` of the `n`-th iterates of `next`, started
  from the unit function at `(c, 0)`, for `c` in `cs`.

Nothing here refers to permutations as such: that the tables are correct is checked in `OrderFiveChecks.lean`.
-/

open Finset

namespace PathGap.OrderFive

/-! ### Tables -/

/-- The number with base-`2 ^ b` digits `l`, least significant first. -/
def joinHex (b : ℕ) (l : List ℕ) : ℕ := l.foldr (fun a n => a + 2 ^ b * n) 0

/-- The images of the 120 permutations, in lexicographic order: digit `5 * i + k` (base 16) is the image of `k`. -/
@[irreducible] def permTab : ℕ := joinHex 400 [
  0x2314032140124302143014230412302413042130134203142014320413203412043120234103241024310423103421043210,
  0x0423140231240314203103421304210432140321340214302123401324012430142301342014320112340213401324031240,
  0x0341230412043124031234012430121340231402143024130234102431020234120341032413024123041320410243120431,
  0x2401342013124032140314203412032410342103013421034203142301421304231042014321043204132401321403241032,
  0x1320431204231043210401243102430214320143120432104301423104230412340123140234102302413204130421340213,
  0x0123410234021342013412034210340132410324031243012413024310240231420314032143021423014320141230421304]

/-- The index of a permutation: digit `∑ k < 4, σ k * 5 ^ k` (base 256) is the index of `σ`. -/
@[irreducible] def rankTab : ℕ := joinHex 400 [
  0x005c44000074003e00006e560000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0000462e00000000000070000020006a003800000000000000005e002c007600002600000000000068500000000000000000,
  0x005a42000072003c00006c540000000000000000000000000000000000000000402800005800220000523a00000000000000,
  0x005f000014770000000e00000000000000000000624a00000000000000000000000000000000000000000000000000000000,
  0x00000000000000410010005900000a0000000000004c34000000004700160000000000710000000800000000006400320000,
  0x005d000012750000000c000000000000000000006048000000005b002a0073000024000000000000664e0000000000000000,
  0x0000002f17000000000000000000006b000000026500001a0000000000000000000000000000000000000000000000000000,
  0x0000432b0000000000006d00001e00670036000000000000000000000000000000291100000000000053000004004d001c00,
  0x0000002d150000000000000000000069000000006300001800000045001300000000006f0000000600000000006100300000,
  0x00000000000000000000000000230b00003b00050000351d0000000000000000000000000000000000000000000000000000,
  0x000000000000003f000d005700000700000000000049310000000000000000003d25000055001f00004f3700000000000000,
  0x00000000000000000000000000210900003900030000331b000000000000000000270f00000000000051000001004b001900,
  0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

/-- Digit `i` (base 256) is the index of the inverse of permutation `i`. -/
@[irreducible] def invTab : ℕ := joinHex 400 [
  0x1f1e654d634b3533644c624a34326149604831301d1b1c1a19181711150f0b091610140e0a08130d120c0706050304020100,
  0x2d272321765e70584640745c6e56443e6a5268503a382e282c262220735b6d55433d725a6c54423c674f664e37362b252a24,
  0x000000000000000000000000000000000000000000000000000000000000775f71594741755d6f57453f6b5369513b392f29]

/-- Digit `i` (base 16) numbers the conjugacy class of permutation `i`, from `0` to `6`. -/
@[irreducible] def clsTab : ℕ := joinHex 400 [
  0x3556526446644265523153645365645624466542355321566543463556645365566543244221251335523153355321133110,
  0x0000000000000000000000000000000000000000000000000000000000000000000000000000000025466446245625133546]

/-- Digit `i` (base 256) is the index of a permutation that conjugates permutation `i` to the class representative. -/
@[irreducible] def conjTab : ℕ := joinHex 400 [
  0x46463c033c1f2205023d1e3d0423200100214040200100211e5a03030c070a050202060d040b080100090010020100030000,
  0x422b2e1724240e0a350a0808302910291a1a30491c3514432a43162f0c3326072607320d0627062732191833184c2c13122d,
  0x00000000000000000000000000000000000000000000000000000000000025250b0f0b340909283128111b1b4831341d4215]

/-- Digit `120 * c + p` (base `2 ^ 20`) is the shifted entry at the representative of class `c` and `p`. -/
@[irreducible] def fTab : ℕ := joinHex 400 [
  0x069930285f0285f0754e06993152a90285f06993069930285f0285f069930754e152a9152a90699306993152a9152a9435ae,
  0x0285f06993018cf0285f0285f018cf018cf0285f02f52069930754e02f5202f520754e0754e152a90754e0285f152a906993,
  0x069930285f0285f069930754e152a90285f018cf018cf0285f02f520699302f52018cf069930285f0285f018cf018cf02f52,
  0x0285f06993018cf02f520285f06993018cf0285f018cf02f520285f018cf0754e02f5202f52018cf018cf0285f02f520754e,
  0x069930285f0285f018cf0285f0754e018cf02f5202f52018cf018cf02f5202f520754e018cf0285f0285f0754e06993152a9,
  0x0754e0285f02f52018cf018cf02f5202f52018cf0754e02f520285f018cf0754e0285f152a906993069930285f02f52018cf,
  0x015f00310e034b601477078a8015f00310e015f0015f00310e0310e015f0074bf015f0015f0078a8078a8015f0152a9015f0,
  0x0310e015f001c36015f0015f001c3601c36015f002edd015f0015f00339603396015f0074bf015f001477034b6015f0078a8,
  0x015f00310e0310e015f0074bf015f0015f001c3601c36015f002edd015f00151e01e65015f00310e015f001c3601e650151e,
  0x0310e015f001e650151e0310e015f001c36015f001e650151e015f001c36015f0033960151e01e6501c36015f003396015f0,
  0x015f00310e015f001c36034b60147701e650151e0151e01e6501e650151e03396015f001c36015f0034b601477078a8015f0,
  0x01477034b60151e01e6501e650151e0151e01e65015f003396015f001c3601477034b6015f0078a8015f00310e0151e01e65,
  0x015f0034b6013ce021ab015f0015f0034b6015f0015f0034b6034b6015f00754e015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f001f83015f0015f001ec001ec0015f003396015f0015f00159301593015f0015f0015f0021ab013ce015f0015f0,
  0x015f0015f0015f0015f0015f0015f0015f001f8301f83015f003396015f00193b0154e015f0015f0015f001f830154e0193b,
  0x015f0015f00154e0193b015f0015f001ec0015f00154e0193b015f001ec0015f0015930193b0154e01ec0015f001593015f0,
  0x015f0015f0015f001ec0015f0015f001f83015930193b0154e01f830159303396015f001ec0015f0015f0015f0015f0015f0,
  0x015f0015f00159301f830154e0193b0159301f83015f003396015f001ec0015f0015f0015f0015f0015f0015f00193b0154e,
  0x015f00102601026016b3015f0015f00310e015f0015f0010260310e015f0016b3015f0015f00000006993015f0015f0015f0,
  0x015f0015f001daf015f0015f0014b201daf015f001656015f0015f000f5402edd015f0015f0015f0016b30310e015f0015f0,
  0x015f0010260310e015f0016b3015f0015f0014b201daf015f001656015f00165601daf015f0015f0015f0014b2014b201656,
  0x0310e015f0014b201656015f0015f001daf015f001ec0015ba015f001464015f00162f0162f0146401ec0015f0015ba015f0,
  0x015f0015f0015f0014b2015f0015f001464015ba0162f01ec0014640162f015ba015f001ec0015f001026016b3015f0015f0,
  0x015f0015f00162f01ec001464015ba015ba01ec0015f00162f015f001464016b30310e015f0015f0015f0010260165601daf,
  0x015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f001e65015f0015f0013fc01e65015f00162f015f0015f000f5402f52015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f0015f0015f0015f0015f0015f0013fc01e65015f00162f015f00162f01e65015f0015f0015f0013fc013fc0162f,
  0x015f0015f0013fc0162f015f0015f001e65015f0015410193b015f001645015f00156c0156c0164501541015f00193b015f0,
  0x015f0015f0015f0013fc015f0015f0016450193b0156c01541016450156c0193b015f001541015f0015f0015f0015f0015f0,
  0x015f0015f00156c01541016450193b0193b01541015f00156c015f001645015f0015f0015f0015f0015f0015f00162f01e65,
  0x015f0013ce0102601207015f0015f001026015f0015f0010260285f015f001477015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f001471015f0015f00145701c36015f0015ba015f0015f00160801656015f0015f0015f00147701026015f0015f0,
  0x015f0015f0015f0015f0015f0015f0015f0013fc01c36015f001593015f00159301457015f0015f0015f001541013fc014f7,
  0x015f0015f001457014f7015f0015f001457015f001457015ba015f001541015f001608014f70147101457015f001656015f0,
  0x015f0015f0015f001541015f0015f0015410160801593013fc0147101656015ba015f001c36015f0015f0015f0015f0015f0,
  0x015f0015f001608013fc01457014f70165601c36015f001593015f001457015f0015f0015f0015f0015f0015f0015ba01471,
  0x015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f001464015f0015f0014b2018cf015f00151e015f0015f0016080151e015f0015f0015f0015f0015f0015f0015f0,
  0x015f0015f0015f0015f0015f0015f0015f00165f014b2015f001608015f00151e01464015f0015f0015f00154e014b2014f7,
  0x015f0015f00165f0156c015f0015f00154e015f001464014f7015f00165f015f00156c014f7015c3014b2015f0014f7015f0,
  0x015f0015f0015f001686015f0015f00154e0156c0156c0168601464014f70151e015f001464015f0015f0015f0015f0015f0,
  0x015f0015f0016080165f0165f0156c0151e014b2015f001608015f00154e015f0015f0015f0015f0015f0015f0016080154e]
/-- Digit `i` of `n` in base `2 ^ b`. -/
def digit (b n i : ℕ) : ℕ := Nat.mod (Nat.shiftRight n (Nat.mul b i)) (Nat.pow 2 b)

/-- The image of `k` under permutation `i`. -/
def img (i k : ℕ) : ℕ := digit 4 permTab (Nat.add (Nat.mul 5 i) k)

/-- The index of the product (composition) of permutations `i` and `j`. -/
def mulIx (i j : ℕ) : ℕ :=
  digit 8 rankTab (Nat.add (img i (img j 0)) (Nat.mul 5 (Nat.add (img i (img j 1))
    (Nat.mul 5 (Nat.add (img i (img j 2)) (Nat.mul 5 (img i (img j 3))))))))

/-- The index of the inverse of permutation `i`. -/
def invIx (i : ℕ) : ℕ := digit 8 invTab i

/-- The number of the conjugacy class of permutation `i`. -/
def cls (i : ℕ) : ℕ := digit 4 clsTab i

/-- The index of a permutation that conjugates permutation `i` to the representative of its class. -/
def conjIx (i : ℕ) : ℕ := digit 8 conjTab i

/-- The entry `(i, j)` of the matrix `F`, shifted by `5616`: a table lookup after conjugating `i` to the representative
of its class. -/
def fIx (i j : ℕ) : ℕ := digit 20 fTab (Nat.add (Nat.mul 120 (cls i)) (mulIx (mulIx (conjIx i) j) (invIx (conjIx i))))

/-! ### Forcing evaluation -/

/-- `force n k = k n`, but the kernel evaluates `n` to a literal first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

/-- `forceList l k = k l`, but the kernel evaluates the entries of `l` first. -/
def forceList {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun k => k []) (fun a _ ih k => force a fun v => ih fun vs => k (v :: vs)) l

/-- `forceLists l k = k l`, but the kernel evaluates the entries of the lists in `l` first. -/
def forceLists {α : Type} (l : List (List ℕ)) : (List (List ℕ) → α) → α :=
  List.rec (fun k => k []) (fun a _ ih k => forceList a fun v => ih fun vs => k (v :: vs)) l

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem forceList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force a (fun v => forceList l fun vs => k (v :: vs)) = _
    rw [force_eq, ih]

theorem forceLists_eq {α : Type} (l : List (List ℕ)) (k : List (List ℕ) → α) : forceLists l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change forceList a (fun v => forceLists l fun vs => k (v :: vs)) = _
    rw [forceList_eq, ih]

/-! ### The evaluator -/

/-- Entries are computed modulo this number. -/
def modulus : ℕ := 2 ^ 170

/-- The sum of a list. -/
def total (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a ih) l

/-- The scalar product of two lists. -/
def dot (l : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih m => List.rec 0 (fun b m _ => Nat.add (Nat.mul a b) (ih m)) m) l

/-- The number whose base-`2 ^ 200` digits are the residues modulo `modulus` of `s` shifted by the entries of `pos`. -/
def pack (s : ℕ) (pos : List ℕ) : ℕ :=
  List.rec 0 (fun p _ ih => Nat.add (Nat.mod (Nat.shiftRight s p) modulus) (Nat.shiftLeft ih 200)) pos

/-- The list of the numbers `pack (u + dot w x) p`, for `w` in `f` and `p` in `pos`. -/
def zipPack (f pos : List (List ℕ)) (x : List ℕ) (u : ℕ) : List ℕ :=
  List.rec (motive := fun _ => List (List ℕ) → List ℕ) (fun _ => [])
    (fun w _ ih pos => List.rec [] (fun p pos _ => force (Nat.add u (dot w x)) (fun s => pack s p) :: ih pos) pos) f pos

/-- The indices `0, …, 119`. -/
def ixs : List ℕ := List.range 120

/-- All 120 digits equal to `2 ^ 190`, a multiple of `modulus` that keeps the digits below nonnegative. -/
def offset : ℕ := total (ixs.map fun b => Nat.mul (2 ^ 190) (Nat.pow 2 (Nat.mul 200 b)))

/-- One step, followed by `k`. -/
def stepList (f pos : List (List ℕ)) (x : List ℕ) {α : Type} (k : List ℕ → α) : α :=
  force (Nat.sub offset (Nat.mul 5616 (total x))) fun u => forceList (zipPack f pos x u) k

/-- `n` steps, followed by `k`. -/
def iter (f pos : List (List ℕ)) (n : ℕ) {α : Type} : List ℕ → (List ℕ → α) → α :=
  Nat.rec (fun x k => k x) (fun _ ih x k => stepList f pos x fun y => ih y k) n

/-- Row `r` lists the shifted entries `(r⁻¹, p)`. -/
def fRows : List (List ℕ) := ixs.map fun r => ixs.map fun p => fIx (invIx r) p

/-- Row `r` lists the positions of the digits `r⁻¹ a`. -/
def posRows : List (List ℕ) := ixs.map fun r => ixs.map fun a => Nat.mul 200 (mulIx (invIx r) a)

/-- For each `c` in `cs`, the entry `(c, 0)` after `n` steps from the unit function at `(c, 0)`, modulo `modulus`. -/
def run (n : ℕ) (cs : List ℕ) : List ℕ :=
  forceLists fRows fun f => forceLists posRows fun pos =>
    cs.map fun c => iter f pos n (ixs.map fun p => if p = c then 1 else 0) fun x => Nat.mod (x.getD c 0) modulus

/-! ### Correctness of the evaluator -/

/-- One step of the walk, on residues modulo `modulus`. -/
def next (x : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  (2 ^ 190 - 5616 * ∑ p ∈ range 120, x p (mulIx (invIx r) a) +
    ∑ p ∈ range 120, fIx (invIx r) p * x p (mulIx (invIx r) a)) % modulus

/-- The unit function at `(c, 0)`. -/
def unitAt (c p b : ℕ) : ℕ := if p = c ∧ b = 0 then 1 else 0

theorem mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem digit_eq (b n i : ℕ) : digit b n i = n / 2 ^ (b * i) % 2 ^ b := by
  change (n >>> (b * i)) % 2 ^ b = _
  rw [Nat.shiftRight_eq_div_pow]

theorem digit_lt (b n i : ℕ) : digit b n i < 2 ^ b := by
  rw [digit_eq]; exact Nat.mod_lt _ (by positivity)

theorem total_map (n : ℕ) (f : ℕ → ℕ) : total ((List.range n).map f) = ∑ i ∈ range n, f i := by
  rw [Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih

theorem dot_eq_total (l : List ℕ) (f g : ℕ → ℕ) : dot (l.map f) (l.map g) = total (l.map fun i => f i * g i) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a * g a + ·) ih

theorem zipPack_eq (l : List ℕ) (f pos : ℕ → List ℕ) (x : List ℕ) (u : ℕ) :
    zipPack (l.map f) (l.map pos) x u = l.map fun r => pack (u + dot (f r) x) (pos r) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ List.cons (force_eq _ _) ih

theorem pack_map (s n : ℕ) (f : ℕ → ℕ) :
    pack s ((List.range n).map f) = ∑ i ∈ range n, s / 2 ^ f i % modulus * (2 ^ 200) ^ i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Finset.sum_range_succ']
    change (s >>> f 0) % modulus + (pack s ((List.range n).map (f ∘ Nat.succ))) <<< 200 = _
    rw [ih, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Finset.sum_mul, add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by rw [pow_zero, mul_one])
    rw [Function.comp_apply, pow_succ (2 ^ 200) i, mul_assoc]

/-- Reading off a digit. -/
theorem sum_digits (B : ℕ) (d : ℕ → ℕ) (j n : ℕ) (hd : ∀ i < n, d i < B) (hj : j < n) :
    (∑ i ∈ range n, d i * B ^ i) / B ^ j % B = d j := by
  induction j generalizing n d with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    have : ∑ i ∈ range m, d (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range m, d (i + 1) * B ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, mul_one, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd 0 hj)]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 := hd 0 (by omega)
    have : ∑ i ∈ range m, d (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range m, d (i + 1) * B ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_range_succ', pow_zero, mul_one, this, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, add_zero]
    exact ih (fun i => d (i + 1)) m (fun i hi => hd _ (by omega)) (by omega)

/-- The stored form of a function of two indices. -/
def stored (x : ℕ → ℕ → ℕ) : List ℕ := ixs.map fun p => ∑ b ∈ range 120, x p b * (2 ^ 200) ^ b

theorem offset_eq : offset = ∑ b ∈ range 120, 2 ^ 190 * (2 ^ 200) ^ b := by
  rw [offset, ixs, total_map]
  exact Finset.sum_congr rfl fun b _ => congrArg (2 ^ 190 * ·) (pow_mul 2 200 b)

theorem fIx_lt (i j : ℕ) : fIx i j < 2 ^ 20 := digit_lt _ _ _

theorem next_lt (x : ℕ → ℕ → ℕ) (r a : ℕ) : next x r a < modulus := Nat.mod_lt _ (by unfold modulus; positivity)

theorem stepList_eq (hm : ∀ i < 120, ∀ j < 120, mulIx (invIx i) j < 120) (x : ℕ → ℕ → ℕ)
    (hx : ∀ p b, x p b < modulus) {α : Type} (k : List ℕ → α) :
    stepList fRows posRows (stored x) k = k (stored (next x)) := by
  have hsum : ∀ b, ∑ p ∈ range 120, x p b ≤ 120 * modulus := fun b => by
    simpa using Finset.sum_le_card_nsmul (range 120) (fun p => x p b) modulus fun p _ => (hx p b).le
  have hM : modulus = 2 ^ 170 := rfl
  have hu : offset - 5616 * total (stored x) =
      ∑ b ∈ range 120, (2 ^ 190 - 5616 * ∑ p ∈ range 120, x p b) * (2 ^ 200) ^ b := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [offset_eq, stored, ixs, total_map, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul, Nat.sub_add_cancel]
    have := hsum b
    omega
  have hdot : ∀ r, dot (ixs.map fun p => fIx (invIx r) p) (stored x) =
      ∑ b ∈ range 120, (∑ p ∈ range 120, fIx (invIx r) p * x p b) * (2 ^ 200) ^ b := fun r => by
    rw [stored, dot_eq_total, ixs, total_map]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  unfold stepList
  rw [force_eq, forceList_eq, Nat.sub_eq, Nat.mul_eq, hu, fRows, posRows, zipPack_eq, stored.eq_1 (next x)]
  refine congrArg k ?_
  refine List.map_congr_left fun r hr => ?_
  rw [hdot, ← Finset.sum_add_distrib, ixs, pack_map]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hj := hm r (List.mem_range.mp hr) a (Finset.mem_range.mp ha)
  refine congrArg₂ HMul.hMul ?_ rfl
  rw [Nat.mul_eq]
  simp_rw [← add_mul]
  rw [pow_mul, ← Nat.mod_mod_of_dvd _ (show modulus ∣ 2 ^ 200 from pow_dvd_pow 2 (by norm_num)),
    sum_digits _ _ _ _ _ hj, next]
  intro b _
  have h1 : ∑ p ∈ range 120, fIx (invIx r) p * x p b ≤ 120 * (2 ^ 20 * modulus) := by
    simpa using Finset.sum_le_card_nsmul (range 120) (fun p => fIx (invIx r) p * x p b) (2 ^ 20 * modulus)
      fun p _ => Nat.mul_le_mul (fIx_lt _ _).le (hx p b).le
  omega

theorem iter_eq (hm : ∀ i < 120, ∀ j < 120, mulIx (invIx i) j < 120) (n : ℕ) (x : ℕ → ℕ → ℕ)
    (hx : ∀ p b, x p b < modulus) {α : Type} (k : List ℕ → α) :
    iter fRows posRows n (stored x) k = k (stored (next^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (stepList_eq hm x hx _).trans (ih _ (next_lt x))

theorem unitAt_lt (c p b : ℕ) : unitAt c p b < modulus := by
  unfold unitAt modulus; split_ifs <;> norm_num

/-- The unit function in stored form. -/
theorem stored_unitAt (c : ℕ) : (ixs.map fun p => if p = c then 1 else 0) = stored (unitAt c) := by
  refine List.map_congr_left fun p _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by norm_num)) fun b _ hb => by
    rw [unitAt, ite_eq_right fun h => hb h.2, zero_mul], pow_zero, mul_one]
  exact if_congr (by simp) rfl rfl

/-- Reading the entry `(c, 0)` off the stored form. -/
theorem stored_getD_mod (x : ℕ → ℕ → ℕ) (hx : ∀ p b, x p b < modulus) (c : ℕ) (hc : c < 120) :
    (stored x).getD c 0 % modulus = x c 0 := by
  have hget : (stored x).getD c 0 = ∑ b ∈ range 120, x c b * (2 ^ 200) ^ b := by
    rw [stored, ixs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some]
  have h : modulus < 2 ^ 200 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 := sum_digits (2 ^ 200) (x c) 0 120 (fun b _ => (hx c b).trans h) (by norm_num)
  rw [pow_zero, Nat.div_one] at h2
  rw [hget, ← Nat.mod_mod_of_dvd _ (show modulus ∣ 2 ^ 200 from pow_dvd_pow 2 (by norm_num)), h2,
    Nat.mod_eq_of_lt (hx c 0)]

/-- What the evaluator computes. -/
theorem run_eq (hm : ∀ i < 120, ∀ j < 120, mulIx (invIx i) j < 120) (n : ℕ) (cs : List ℕ) (hc : ∀ c ∈ cs, c < 120) :
    run n cs = cs.map fun c => next^[n] (unitAt c) c 0 := by
  unfold run
  rw [forceLists_eq, forceLists_eq]
  refine List.map_congr_left fun c hcs => ?_
  have hlt : ∀ p b, next^[n] (unitAt c) p b < modulus := by
    cases n with
    | zero => exact unitAt_lt c
    | succ n => intro p b; rw [Function.iterate_succ_apply']; exact next_lt _ _ _
  rw [stored_unitAt, iter_eq hm n _ (unitAt_lt c), mod_eq, stored_getD_mod _ hlt c (hc c hcs)]

end PathGap.OrderFive
