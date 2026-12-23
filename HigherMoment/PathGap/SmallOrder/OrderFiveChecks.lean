import PathGap.SmallOrder.OrderFiveProgram

/-!
# Order five: the finite checks

Every numerical fact used for the trace criterion of order five, decided by the Lean kernel (`decide +kernel`, no
compiled code and no additional axiom).

* `mulIx_spec`, `ixs_spec`, `conj_spec`: the tables of products, inverses and conjugators are correct;
* `gram_inverse_check`: the class function `wOf / 778377600` inverts `9 ^ (number of cycles)` under convolution;
* `f_check`: `fIx - 5616` is `1 / 2880` times the matrix `∑ s, w (q⁻¹ s) g (s) g (s⁻¹ p)`;
* `f_abs_check`: the absolute row sums of that matrix;
* `run_check`: the diagonal entries of the eighth power of the walk, one for each conjugacy class;
* `sum_check`: their sum over all permutations.
-/

namespace PathGap.OrderFive

/-- The representative of class `c`. -/
def rep (c : ℕ) : ℕ := [0, 1, 7, 3, 27, 9, 33].getD c 0

/-- The number of cycles of the permutations in class `c`. -/
def cycOf (c : ℕ) : ℕ := [5, 4, 3, 3, 2, 2, 1].getD c 0

/-- The number of fixed points of the permutations in class `c`. -/
def fixOf (c : ℕ) : ℕ := [5, 3, 1, 2, 0, 1, 0].getD c 0

/-- `778377600` times the convolution inverse of `9 ^ (number of cycles)`, on class `c`. -/
def wOf (c : ℕ) : ℤ := [15057, -1817, 237, 432, -62, -127, 42].getD c 0

/-- The diagonal entry of the eighth power of the walk at class `c`, times `270270 ^ 8`. -/
def valOf (c : ℕ) : ℤ :=
  [28469689663570940245399967618938448100000000,
    1867896338826889389500691875478551579841,
    175010175476668714087921171119235974,
    84565709548968568994911811524621473,
    12808395575075235712330310859792,
    -703215626748597010613043406425771,
    51123043680361421894287323840].getD c 0

/-- The scalar product of a list of integers and a list of natural numbers. -/
def dotInt (l : List ℤ) : List ℕ → ℤ :=
  List.rec (fun _ => 0)
    (fun a _ ih m => List.rec 0 (fun b m _ => Int.add (Int.mul a (Int.ofNat b)) (ih m)) m) l

theorem dotInt_map (l : List ℕ) (f : ℕ → ℤ) (g : ℕ → ℕ) :
    dotInt (l.map f) (l.map g) = (l.map fun i => f i * (g i : ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a * (g a : ℤ) + ·) ih

theorem mulIx_spec : ∀ i < 120, ∀ j < 120, mulIx i j < 120 ∧ ∀ k < 5, img (mulIx i j) k = img i (img j k) := by
  decide +kernel

theorem ixs_spec : ∀ i < 120, invIx i < 120 ∧ mulIx i (invIx i) = 0 ∧ mulIx (invIx i) i = 0 ∧ mulIx i 0 = i ∧
    ∀ k < 5, img i k < 5 := by
  decide +kernel

theorem img_zero : ∀ k < 5, img 0 k = k := by decide +kernel

theorem conj_spec : ∀ i < 120, cls i < 7 ∧ conjIx i < 120 ∧
    mulIx (conjIx i) i = mulIx (rep (cls i)) (conjIx i) := by
  decide +kernel

theorem rep_spec : ∀ c < 7, rep c < 120 ∧ cls (rep c) = c := by decide +kernel

theorem gram_inverse_check : ∀ c < 7, ((List.range 120).map fun s =>
    wOf (cls s) * (9 : ℤ) ^ cycOf (cls (mulIx (invIx s) (rep c)))).sum = if c = 0 then 778377600 else 0 := by
  decide +kernel

/-- The matrix with entries `g (s⁻¹ p)`, rows indexed by `p`. -/
def gRows : List (List ℕ) := ixs.map fun p => ixs.map fun s => 3 ^ cycOf (cls (mulIx (invIx s) p))

theorem f_check_forced : (forceLists gRows fun G => (List.range 7).map fun c => G.map fun g =>
      dotInt (ixs.map fun s => wOf (cls (mulIx (invIx (rep c)) s)) * 3 ^ cycOf (cls s)) g) =
    (List.range 7).map fun c => ixs.map fun p => 2880 * (Int.ofNat (fIx (rep c) p) - 5616) := by
  decide +kernel

theorem f_check (c : ℕ) (hc : c < 7) (p : ℕ) (hp : p < 120) : ((List.range 120).map fun s =>
      wOf (cls (mulIx (invIx (rep c)) s)) * 3 ^ cycOf (cls s) *
        ((3 ^ cycOf (cls (mulIx (invIx s) p)) : ℕ) : ℤ)).sum = 2880 * ((fIx (rep c) p : ℤ) - 5616) := by
  have h := f_check_forced
  rw [forceLists_eq] at h
  have h1 := List.map_inj_left.mp h c (List.mem_range.mpr hc)
  rw [gRows, List.map_map] at h1
  have h2 := List.map_inj_left.mp h1 p (List.mem_range.mpr hp)
  rw [Function.comp_apply, dotInt_map] at h2
  exact h2

theorem f_abs_check : ∀ c < 7, ((List.range 120).map fun p => |(fIx (rep c) p : ℤ) - 5616|).sum ≤ 2164680 := by
  decide +kernel

theorem run_check : run 8 ((List.range 7).map rep) =
    (List.range 7).map fun c => (valOf c % (2 : ℤ) ^ 170).toNat := by
  decide +kernel

theorem conj_rep_spec : ∀ c < 7, ∀ p < 120,
    mulIx (mulIx (conjIx (rep c)) p) (invIx (conjIx (rep c))) = p := by
  decide +kernel

theorem sum_check : ((List.range 120).map fun i => valOf (cls i)).sum =
    28488372922586958330788988824727797816962350 := by
  decide +kernel

end PathGap.OrderFive
