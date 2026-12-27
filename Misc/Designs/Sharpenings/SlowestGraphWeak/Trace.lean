import Designs.ApproxDesign.StrongMono
import Misc.Designs.Sharpenings.GridSpeed.RelativeLower
import Misc.Designs.StrongDesign.RandomEdge.Same

/-!
# The trace of the averaged gate on sets of sites

`avgCharMat r w` is the matrix of one gate on a random edge with law `w`, acting on the characters of sets of sites. Its
entries are nonnegative. If `T` random gates give a weak 2-design with relative error `ε`, then the trace of the `T`-th
power is at most `2 (1 + ε)`. The empty set and the set of all sites already contribute `2`, so the diagonal entries at
all other sets have a sum of at most `2 ε`. The same bound for a fixed circuit is in
`Misc/Designs/Sharpenings/GridSpeed/RelativeLower.lean`.

The diagonal entries are bounded below by comparison with a tridiagonal matrix `pathMat`, for a set that moves along a
path. The powers of `pathMat` are bounded with one explicit vector `bump`, a cosine around a site of the path, and the
Cauchy-Schwarz inequality; no eigenvalues are needed.

## Main results

* `trace_pow_le_of_isRelativeDesign`: the trace bound.
* `pow_entry_le`: a smaller matrix on a subset of the indices has smaller powers.
* `pow_le_pathMat_diag`: the diagonal entries of the powers of `pathMat`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration

/-! ## Powers of nonnegative matrices -/

section Pow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The powers of a matrix with nonnegative entries have nonnegative entries. -/
theorem pow_entry_nonneg {K : Matrix κ κ ℝ} (hK : ∀ a b, 0 ≤ K a b) (t : ℕ) (a b : κ) : 0 ≤ (K ^ t) a b := by
  induction t generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih c) (hK c b)

/-- A smaller matrix on a subset of the indices has smaller powers. -/
theorem pow_entry_le {M : Matrix ι ι ℝ} {K : Matrix κ κ ℝ} {f : ι → κ} (hf : Function.Injective f)
    (hM : ∀ i j, 0 ≤ M i j) (hK : ∀ a b, 0 ≤ K a b) (h : ∀ i j, M i j ≤ K (f i) (f j)) (t : ℕ) (i j : ι) :
    (M ^ t) i j ≤ (K ^ t) (f i) (f j) := by
  induction t generalizing j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · have hf' : f i = f j := congrArg f hij
      exact le_of_eq ((ite_eq_left hij).trans (ite_eq_left hf').symm)
    · rw [ite_eq_right hij]
      split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ k, (M ^ t) i k * M k j ≤ ∑ k, (K ^ t) (f i) (f k) * K (f k) (f j) :=
          Finset.sum_le_sum fun k _ => mul_le_mul (ih k) (h k j) (hM k j) (pow_entry_nonneg hK t _ _)
      _ = ∑ b ∈ Finset.univ.image f, (K ^ t) (f i) b * K b (f j) :=
          (Finset.sum_image (f := fun b => (K ^ t) (f i) b * K b (f j)) fun x _ y _ hxy => hf hxy).symm
      _ ≤ ∑ b, (K ^ t) (f i) b * K b (f j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun b _ _ => mul_nonneg (pow_entry_nonneg hK t _ _) (hK _ _)

/-- `M c ≥ l c` gives `M ^ t c ≥ l ^ t c`. -/
theorem pow_mul_le_sum {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {c : ι → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ i, l * c i ≤ ∑ k, M i k * c k) (t : ℕ) (i : ι) : l ^ t * c i ≤ ∑ k, (M ^ t) i k * c k := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have e : ∀ k, (M ^ (t + 1)) i k * c k = ∑ m, (M ^ t) i m * (M m k * c k) := fun k => by
      rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
    calc l ^ (t + 1) * c i = l * (l ^ t * c i) := by ring
      _ ≤ l * ∑ m, (M ^ t) i m * c m := mul_le_mul_of_nonneg_left ih hl
      _ = ∑ m, (M ^ t) i m * (l * c m) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m, (M ^ t) i m * ∑ k, M m k * c k :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (pow_entry_nonneg hM t i m)
      _ = ∑ m, ∑ k, (M ^ t) i m * (M m k * c k) := Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
      _ = ∑ k, ∑ m, (M ^ t) i m * (M m k * c k) := Finset.sum_comm
      _ = ∑ k, (M ^ (t + 1)) i k * c k := Finset.sum_congr rfl fun k _ => (e k).symm

/-- Even powers: the vector `M ^ t (i, ·)` has a sum of at least `l ^ t` over `s`, and `(M ^ (2 t)) i i` is the sum of
its squares. -/
private theorem pow_even_le {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (hs : M.transpose = M) {c : ι → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (h : ∀ i, l * c i ≤ ∑ k, M i k * c k) (hc1 : ∀ k, c k ≤ 1) {s : Finset ι}
    (hcs : ∀ k, k ∉ s → c k = 0) {i : ι} (hi : c i = 1) (t : ℕ) :
    l ^ (2 * t) ≤ s.card * (M ^ (2 * t)) i i := by
  have hx : ∀ k, 0 ≤ (M ^ t) i k := pow_entry_nonneg hM t i
  have h1 : l ^ t ≤ ∑ k ∈ s, (M ^ t) i k := by
    have h2 := pow_mul_le_sum hM hl h t i
    rw [hi, mul_one] at h2
    have h3 : ∑ k ∈ s, (M ^ t) i k * c k = ∑ k, (M ^ t) i k * c k :=
      Finset.sum_subset (Finset.subset_univ s) fun k _ hk => by rw [hcs k hk, mul_zero]
    calc l ^ t ≤ ∑ k, (M ^ t) i k * c k := h2
      _ = ∑ k ∈ s, (M ^ t) i k * c k := h3.symm
      _ ≤ ∑ k ∈ s, (M ^ t) i k := Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hx k) (hc1 k)
  have hT : (M ^ t).transpose = M ^ t := by rw [Matrix.transpose_pow, hs]
  have hsymm : ∀ k, (M ^ t) k i = (M ^ t) i k := fun k => congrFun (congrFun hT i) k
  have hd : (M ^ (2 * t)) i i = ∑ k, (M ^ t) i k ^ 2 := by
    rw [two_mul t, pow_add M t t, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hsymm k, sq]
  calc l ^ (2 * t) = (l ^ t) ^ 2 := by rw [mul_comm 2 t, pow_mul]
    _ ≤ (∑ k ∈ s, (M ^ t) i k) ^ 2 := pow_le_pow_left₀ (pow_nonneg hl t) h1 2
    _ ≤ s.card * ∑ k ∈ s, (M ^ t) i k ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * ∑ k, (M ^ t) i k ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun k _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = s.card * (M ^ (2 * t)) i i := by rw [hd]

/-- **Diagonal entries of the powers of a symmetric nonnegative matrix** from one vector `c` with `M c ≥ l c`, supported
in `s`. For even powers this is the Cauchy-Schwarz inequality; for odd powers one more factor `M i i ≥ 1/2` is used. -/
theorem pow_le_diag {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (hs : M.transpose = M) {c : ι → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (h : ∀ i, l * c i ≤ ∑ k, M i k * c k) (hc1 : ∀ k, c k ≤ 1) {s : Finset ι}
    (hcs : ∀ k, k ∉ s → c k = 0) {i : ι} (hi : c i = 1) (hd : 1 / 2 ≤ M i i) (T : ℕ) :
    l ^ T ≤ 2 * s.card * (M ^ T) i i := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' T
  · rw [ht]
    have h1 := pow_even_le hM hs hl h hc1 hcs hi t
    have h2 : 0 ≤ (s.card : ℝ) * (M ^ (2 * t)) i i :=
      mul_nonneg (Nat.cast_nonneg _) (pow_entry_nonneg hM (2 * t) i i)
    linarith only [h1, h2]
  · rw [ht]
    have h1 := pow_even_le hM hs hl h hc1 hcs hi t
    have h2 : (M ^ (2 * t)) i i * (1 / 2) ≤ (M ^ (2 * t + 1)) i i := by
      calc (M ^ (2 * t)) i i * (1 / 2) ≤ (M ^ (2 * t)) i i * M i i :=
            mul_le_mul_of_nonneg_left hd (pow_entry_nonneg hM (2 * t) i i)
        _ ≤ ∑ k, (M ^ (2 * t)) i k * M k i :=
            Finset.single_le_sum (f := fun k => (M ^ (2 * t)) i k * M k i)
              (fun k _ => mul_nonneg (pow_entry_nonneg hM (2 * t) i k) (hM k i)) (Finset.mem_univ i)
        _ = (M ^ (2 * t + 1)) i i := by rw [pow_succ M (2 * t), Matrix.mul_apply]
    have h3 : (s.card : ℝ) * ((M ^ (2 * t)) i i * (1 / 2)) ≤ s.card * (M ^ (2 * t + 1)) i i :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h4 : l ^ (2 * t + 1) ≤ l ^ (2 * t) := pow_le_pow_of_le_one hl hl1 (Nat.le_succ _)
    linarith only [h1, h3, h4]

/-- An index that is fixed with weight `1`. -/
theorem one_le_pow_diag {K : Matrix κ κ ℝ} (hK : ∀ a b, 0 ≤ K a b) {a : κ} (h : K a a = 1) (t : ℕ) :
    1 ≤ (K ^ t) a a := by
  induction t with
  | zero => exact le_of_eq (by rw [pow_zero, Matrix.one_apply_eq])
  | succ t ih =>
    calc 1 ≤ (K ^ t) a a := ih
      _ = (K ^ t) a a * K a a := by rw [h, mul_one]
      _ ≤ ∑ b, (K ^ t) a b * K b a :=
          Finset.single_le_sum (f := fun b => (K ^ t) a b * K b a)
            (fun b _ => mul_nonneg (pow_entry_nonneg hK t a b) (hK b a)) (Finset.mem_univ a)
      _ = (K ^ (t + 1)) a a := by rw [pow_succ K t, Matrix.mul_apply]

/-- A change of coordinates `P C = C K` passes to powers. -/
private theorem pow_mul_eq_mul_pow {P : Matrix κ κ ℝ} {K : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} (h : P * C = C * K)
    (t : ℕ) : P ^ t * C = C * K ^ t := by
  induction t with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ t ih =>
    calc P ^ (t + 1) * C = P ^ t * P * C := by rw [pow_succ P t]
      _ = P ^ t * (P * C) := Matrix.mul_assoc _ _ _
      _ = P ^ t * (C * K) := by rw [h]
      _ = P ^ t * C * K := (Matrix.mul_assoc _ _ _).symm
      _ = C * K ^ t * K := by rw [ih]
      _ = C * (K ^ t * K) := Matrix.mul_assoc _ _ _
      _ = C * K ^ (t + 1) := by rw [pow_succ K t]

end Pow

/-! ## The averaged gate on sets of sites -/

variable {n : ℕ}

/-- One gate on a random edge with law `w`, acting on the characters of sets of sites. -/
def avgCharMat (r : ℝ) (w : Edge n → ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  ∑ e, w e • charMat r (toGate e)

/-- The entries are averages of the entries for one gate. -/
theorem avgCharMat_apply (r : ℝ) (w : Edge n → ℝ) (U A : Finset (Fin n)) :
    avgCharMat r w U A = ∑ e, w e * charMat r (toGate e) U A := by
  simp only [avgCharMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The entries are nonnegative. -/
theorem avgCharMat_nonneg {r : ℝ} (hr : 1 < r) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (U A : Finset (Fin n)) :
    0 ≤ avgCharMat r w U A := by
  rw [avgCharMat_apply]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (h0 e) (charMat_nonneg hr (toGate e) U A)

/-- The empty set and the set of all sites are fixed. -/
theorem avgCharMat_of_not_live (r : ℝ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) {A : Finset (Fin n)} (hA : ¬ IsLive A) :
    avgCharMat r w A A = 1 := by
  have h2 : ∀ e, w e * charMat r (toGate e) A A = w e := fun e => by
    rw [charMat_of_not_live r (toGate e) hA A, ite_eq_left rfl, mul_one]
  calc avgCharMat r w A A = ∑ e, w e * charMat r (toGate e) A A := avgCharMat_apply r w A A
    _ = ∑ e, w e := Finset.sum_congr rfl fun e _ => h2 e
    _ = 1 := h1

/-- The averaged gate on signs and on sets of sites, related by the matrix of the characters. -/
private theorem avgKernel_mul_charBasis {r : ℝ} (hr : 1 < r) (w : Edge n → ℝ) :
    avgKernel r (gateW w) * charBasis n = charBasis n * avgCharMat r w := by
  rw [avgKernel_gateW, avgCharMat, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, gate_mul_charBasis hr, Matrix.mul_smul]

/-- Matrices related by the matrix of the characters have the same trace, because the characters are orthogonal. -/
private theorem trace_eq_of_mul_charBasis {P : Matrix (Config n) (Config n) ℝ}
    {K : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ} (h : P * charBasis n = charBasis n * K) :
    P.trace = K.trace := by
  have h1 : P * (charBasis n * (charBasis n).transpose) = charBasis n * K * (charBasis n).transpose := by
    rw [← h, Matrix.mul_assoc]
  rw [charBasis_mul_transpose, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    transpose_mul_charBasis, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul] at h2
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) h2

/-- The trace in the basis of characters. -/
theorem trace_avgKernel_pow {r : ℝ} (hr : 1 < r) (w : Edge n → ℝ) (T : ℕ) :
    (avgKernel r (gateW w) ^ T).trace = (avgCharMat r w ^ T).trace :=
  trace_eq_of_mul_charBasis (pow_mul_eq_mul_pow (avgKernel_mul_charBasis hr w) T)

/-- The power of the averaged sign kernel is the mean of the kernels of `T` independent edges. -/
private theorem avgKernel_pow_eq_mean (r : ℝ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (σ τ : Config n) : (avgKernel r (gateW w) ^ T) σ τ =
      (StrongKDesign.iidSchedule w h0 h1 T).mean fun S => schedKernel r (toGateList S.get) σ τ := by
  have e1 : (avgKernel r (gateW w) ^ T) σ τ =
      ∑ S : Fin T → Edge n, schedWeight w S * schedKernel r (toGateList S) σ τ := by
    rw [← sum_schedWeight_schedKernel r w T]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e1]
  change _ = ∑ S : Fin T → Edge n, schedWeight w S * schedKernel r (toGateList (List.ofFn S).get) σ τ
  refine Finset.sum_congr rfl fun S _ => ?_
  exact congrArg (fun z => schedWeight w S * z)
    (Boundary.apply_get_ofFn S fun _ R => schedKernel r (toGateList R) σ τ).symm

/-- **The trace of a weak 2-design with relative error `ε`** is at most `2 (1 + ε)`. The circuit has no one-site
gates. -/
theorem trace_pow_le_of_isRelativeDesign {q T : ℕ} {w : Edge n → ℝ} {ε : ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : 0 ≤ ε)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q w T) 2 ε) :
    (avgCharMat (q : ℝ) w ^ T).trace ≤ 2 * (1 + ε) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1 T] at h
  have hm : (StrongKDesign.iidSchedule w h0 h1 T).MomentLe q (1 + ε) :=
    ((StrongKDesign.moment_iff_weakRelLe (by omega) _ ε).2
      ((StrongKDesign.isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).1 h)).2
  have hd : ∀ σ : Config n, (avgKernel (q : ℝ) (gateW w) ^ T) σ σ ≤ (1 + ε) * sectorKernel (q : ℝ) σ σ := fun σ =>
    (avgKernel_pow_eq_mean (q : ℝ) h0 h1 T σ σ).le.trans (mean_schedKernel_le_of_momentLe hn hq hm σ σ)
  rw [← trace_avgKernel_pow hq' w T]
  calc _ ≤ ∑ σ : Config n, (1 + ε) * sectorKernel (q : ℝ) σ σ := Finset.sum_le_sum fun σ _ => hd σ
    _ = (∑ σ : Config n, sectorKernel (q : ℝ) σ σ) * (1 + ε) := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ 2 * (1 + ε) :=
      mul_le_mul_of_nonneg_right (RelativeLower.sum_sectorKernel_diag hq') (by linarith only [hε])

/-! ## A tridiagonal matrix -/

/-- Stay with weight `x`, move to a neighbour on the path `0, …, L - 1` with weight `y`. -/
def pathMat (L : ℕ) (x y : ℝ) : Matrix (Fin L) (Fin L) ℝ := fun i j =>
  if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0

/-- The test vector: a cosine around the index `j`, zero at distance `m` or more. -/
def bump {L : ℕ} (m j : ℕ) (k : Fin L) : ℝ :=
  if j < k.1 + m ∧ k.1 < j + m then Real.cos (Real.pi / ((2 * m : ℕ) : ℝ) * ((k.1 : ℝ) - j)) else 0

private theorem pathMat_self {L : ℕ} (x y : ℝ) (i : Fin L) : pathMat L x y i i = x := by
  change (if i = i then x else if i.1 + 1 = i.1 ∨ i.1 + 1 = i.1 then y else 0) = x
  exact ite_eq_left rfl

private theorem pathMat_of_adj {L : ℕ} (x y : ℝ) {i j : Fin L} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    pathMat L x y i j = y := by
  have hij : i ≠ j := fun e => by
    have e' : i.1 = j.1 := congrArg Fin.val e
    omega
  change (if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0) = y
  rw [ite_eq_right hij]
  exact ite_eq_left h

private theorem pathMat_of_not_adj {L : ℕ} (x y : ℝ) {i j : Fin L} (hij : i ≠ j)
    (h : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) : pathMat L x y i j = 0 := by
  change (if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0) = 0
  rw [ite_eq_right hij]
  exact ite_eq_right h

private theorem pathMat_nonneg {L : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : Fin L) :
    0 ≤ pathMat L x y i j := by
  change 0 ≤ (if i = j then x else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then y else 0)
  split_ifs
  · exact hx
  · exact hy
  · exact le_refl 0

private theorem pathMat_comm {L : ℕ} (x y : ℝ) (i j : Fin L) : pathMat L x y j i = pathMat L x y i j := by
  by_cases h : i = j
  · subst h
    rfl
  · by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · exact (pathMat_of_adj x y h2.symm).trans (pathMat_of_adj x y h2).symm
    · exact (pathMat_of_not_adj x y (Ne.symm h) fun h3 => h2 h3.symm).trans (pathMat_of_not_adj x y h h2).symm

private theorem pathMat_transpose (L : ℕ) (x y : ℝ) : (pathMat L x y).transpose = pathMat L x y := by
  ext i j
  rw [Matrix.transpose_apply]
  exact pathMat_comm x y i j

private theorem bump_of_mem {L m j : ℕ} {k : Fin L} (h : j < k.1 + m ∧ k.1 < j + m) :
    bump m j k = Real.cos (Real.pi / ((2 * m : ℕ) : ℝ) * ((k.1 : ℝ) - j)) := by
  unfold bump
  exact ite_eq_left h

private theorem bump_of_not_mem {L m j : ℕ} {k : Fin L} (h : ¬ (j < k.1 + m ∧ k.1 < j + m)) :
    bump m j k = 0 := by
  unfold bump
  exact ite_eq_right h

/-- At distance `m` the angle is a right angle. -/
private theorem angle_mul {m : ℕ} (hm : 1 ≤ m) : Real.pi / ((2 * m : ℕ) : ℝ) * (m : ℝ) = Real.pi / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_mul_right _ _ hm'.ne']

/-- Up to distance `m` the angle is at most a right angle. -/
private theorem angle_mem {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (h1 : -(m : ℝ) ≤ u) (h2 : u ≤ m) :
    -(Real.pi / 2) ≤ Real.pi / ((2 * m : ℕ) : ℝ) * u ∧ Real.pi / ((2 * m : ℕ) : ℝ) * u ≤ Real.pi / 2 := by
  have ht : 0 ≤ Real.pi / ((2 * m : ℕ) : ℝ) := div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h1 ht
  have h4 := mul_le_mul_of_nonneg_left h2 ht
  rw [mul_neg, angle_mul hm] at h3
  rw [angle_mul hm] at h4
  exact ⟨h3, h4⟩

theorem bump_self {L : ℕ} {m : ℕ} (hm : 1 ≤ m) (j : Fin L) : bump m j.1 j = 1 := by
  have h : j.1 < j.1 + m ∧ j.1 < j.1 + m := ⟨by omega, by omega⟩
  rw [bump_of_mem h, sub_self, mul_zero, Real.cos_zero]

/-- The argument of the cosine lies in `[-π/2, π/2]`. -/
theorem bump_nonneg_le_one {L : ℕ} (m j : ℕ) (k : Fin L) : 0 ≤ bump m j k ∧ bump m j k ≤ 1 := by
  by_cases h : j < k.1 + m ∧ k.1 < j + m
  · rw [bump_of_mem h]
    have hm : 1 ≤ m := by omega
    have h1 : (j : ℝ) ≤ (k.1 : ℝ) + m := by exact_mod_cast h.1.le
    have h2 : (k.1 : ℝ) ≤ (j : ℝ) + m := by exact_mod_cast h.2.le
    have h3 := angle_mem hm (u := (k.1 : ℝ) - j) (by linarith only [h1]) (by linarith only [h2])
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨h3.1, h3.2⟩, Real.cos_le_one _⟩
  · rw [bump_of_not_mem h]
    exact ⟨le_refl 0, zero_le_one⟩

/-- The support has at most `2 m` indices, because it lies in an interval of this length. -/
theorem card_bump_support_le {L : ℕ} (m j : ℕ) :
    (univ.filter fun k : Fin L => j < k.1 + m ∧ k.1 < j + m).card ≤ 2 * m := by
  have h1 : ((univ.filter fun k : Fin L => j < k.1 + m ∧ k.1 < j + m).image Fin.val) ⊆
      Finset.Ico (j + 1 - m) (j + m) := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    have hk' : j < k.1 + m ∧ k.1 < j + m := (Finset.mem_filter.1 hk).2
    exact Finset.mem_Ico.2 ⟨by omega, hk'.2⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
  omega

/-- The cosine is at most the test vector up to distance `m`, because it vanishes at distance `m`. -/
private theorem cos_le_bump {L m j : ℕ} (hm : 1 ≤ m) {k : Fin L} (h1 : j ≤ k.1 + m) (h2 : k.1 ≤ j + m) :
    Real.cos (Real.pi / ((2 * m : ℕ) : ℝ) * ((k.1 : ℝ) - j)) ≤ bump m j k := by
  by_cases h : j < k.1 + m ∧ k.1 < j + m
  · exact le_of_eq (bump_of_mem h).symm
  · have h3 : j = k.1 + m ∨ k.1 = j + m := by omega
    have h4 : Real.cos (Real.pi / ((2 * m : ℕ) : ℝ) * ((k.1 : ℝ) - j)) = 0 := by
      rcases h3 with h3 | h3
      · have h5 : (j : ℝ) = (k.1 : ℝ) + m := by exact_mod_cast h3
        have h6 : (k.1 : ℝ) - j = -(m : ℝ) := by linarith only [h5]
        rw [h6, mul_neg, angle_mul hm, Real.cos_neg, Real.cos_pi_div_two]
      · have h5 : (k.1 : ℝ) = (j : ℝ) + m := by exact_mod_cast h3
        have h6 : (k.1 : ℝ) - j = (m : ℝ) := by linarith only [h5]
        rw [h6, angle_mul hm, Real.cos_pi_div_two]
    rw [bump_of_not_mem h]
    exact le_of_eq h4

/-- A sum of nonnegative terms is at least its part over three different indices. -/
private theorem three_le_sum {L : ℕ} {F : Fin L → ℝ} (hF : ∀ k, 0 ≤ F k) {i a b : Fin L} (hia : i ≠ a) (hib : i ≠ b)
    (hab : a ≠ b) : F i + (F a + F b) ≤ ∑ k, F k := by
  have hni : i ∉ ({a, b} : Finset (Fin L)) := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hia h
    · exact hib (Finset.mem_singleton.1 h)
  calc F i + (F a + F b) = ∑ k ∈ insert i ({a, b} : Finset (Fin L)), F k := by
        rw [Finset.sum_insert hni, Finset.sum_pair hab]
    _ ≤ ∑ k, F k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hF k

/-- The case of `mul_bump_le` at an index `i` in the support, with neighbours `a` and `b`: the addition theorem for the
cosine. -/
private theorem mul_bump_le_aux {L m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hy : 0 ≤ y) {j : ℕ} {i a b : Fin L}
    (h : j < i.1 + m ∧ i.1 < j + m) (ha : a.1 + 1 = i.1) (hb : i.1 + 1 = b.1) :
    (x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ))) * bump m j i ≤
      pathMat L x y i i * bump m j i + (pathMat L x y i a * bump m j a + pathMat L x y i b * bump m j b) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi / ((2 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  have ha' : (a.1 : ℝ) = (i.1 : ℝ) - 1 := by
    have h1 : (a.1 : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast ha
    linarith only [h1]
  have hb' : (b.1 : ℝ) = (i.1 : ℝ) + 1 := by
    have h1 : (i.1 : ℝ) + 1 = (b.1 : ℝ) := by exact_mod_cast hb
    linarith only [h1]
  have h5 : Real.cos (θ * ((i.1 : ℝ) - j) - θ) ≤ bump m j a := by
    have e : θ * ((i.1 : ℝ) - j) - θ = Real.pi / ((2 * m : ℕ) : ℝ) * ((a.1 : ℝ) - j) := by
      rw [ha', ← hθ]
      ring
    rw [e]
    exact cos_le_bump hm (by omega) (by omega)
  have h6 : Real.cos (θ * ((i.1 : ℝ) - j) + θ) ≤ bump m j b := by
    have e : θ * ((i.1 : ℝ) - j) + θ = Real.pi / ((2 * m : ℕ) : ℝ) * ((b.1 : ℝ) - j) := by
      rw [hb', ← hθ]
      ring
    rw [e]
    exact cos_le_bump hm (by omega) (by omega)
  have hi : bump m j i = Real.cos (θ * ((i.1 : ℝ) - j)) := by
    rw [hθ]
    exact bump_of_mem h
  have h7 : Real.cos (θ * ((i.1 : ℝ) - j) - θ) + Real.cos (θ * ((i.1 : ℝ) - j) + θ) =
      2 * Real.cos θ * Real.cos (θ * ((i.1 : ℝ) - j)) := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have h8 : y * (2 * Real.cos θ * Real.cos (θ * ((i.1 : ℝ) - j))) ≤ y * (bump m j a + bump m j b) := by
    rw [← h7]
    exact mul_le_mul_of_nonneg_left (add_le_add h5 h6) hy
  rw [← hθ, pathMat_self x y i, pathMat_of_adj x y (Or.inr ha), pathMat_of_adj x y (Or.inl hb), hi]
  calc (x + 2 * y * Real.cos θ) * Real.cos (θ * ((i.1 : ℝ) - j)) =
        x * Real.cos (θ * ((i.1 : ℝ) - j)) + y * (2 * Real.cos θ * Real.cos (θ * ((i.1 : ℝ) - j))) := by ring
    _ ≤ x * Real.cos (θ * ((i.1 : ℝ) - j)) + y * (bump m j a + bump m j b) := add_le_add (le_refl _) h8
    _ = x * Real.cos (θ * ((i.1 : ℝ) - j)) + (y * bump m j a + y * bump m j b) := by ring

/-- `pathMat (bump) ≥ l bump` with `l = x + 2 y cos (π / (2 m))`, by the addition theorem for the cosine, which vanishes
at distance `m`. -/
theorem mul_bump_le {L m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {j : ℕ} (h1 : m ≤ j) (h2 : j + m < L)
    (i : Fin L) : (x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ))) * bump m j i ≤
      ∑ k, pathMat L x y i k * bump m j k := by
  have hF : ∀ k : Fin L, 0 ≤ pathMat L x y i k * bump m j k := fun k =>
    mul_nonneg (pathMat_nonneg hx hy i k) (bump_nonneg_le_one m j k).1
  by_cases h : j < i.1 + m ∧ i.1 < j + m
  · have hi0 : 1 ≤ i.1 := by omega
    have hi1 : i.1 + 1 < L := by omega
    have hi2 : i.1 - 1 < L := by omega
    obtain ⟨a, ha⟩ : ∃ a : Fin L, a.1 + 1 = i.1 := ⟨⟨i.1 - 1, hi2⟩, Nat.sub_add_cancel hi0⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin L, i.1 + 1 = b.1 := ⟨⟨i.1 + 1, hi1⟩, rfl⟩
    have hia : i ≠ a := fun e => by
      have e' : i.1 = a.1 := congrArg Fin.val e
      omega
    have hib : i ≠ b := fun e => by
      have e' : i.1 = b.1 := congrArg Fin.val e
      omega
    have hab : a ≠ b := fun e => by
      have e' : a.1 = b.1 := congrArg Fin.val e
      omega
    exact (mul_bump_le_aux hm hy h ha hb).trans
      (three_le_sum (F := fun k => pathMat L x y i k * bump m j k) hF hia hib hab)
  · rw [bump_of_not_mem h, mul_zero]
    exact Finset.sum_nonneg fun k _ => hF k

/-- **Diagonal entries of the powers of `pathMat`** away from the ends: `pow_le_diag` with the vector `bump m j`, whose
support has at most `2 m` indices. -/
theorem pow_le_pathMat_diag {L m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 0 ≤ y)
    (hl : x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) ≤ 1) (T : ℕ) {j : Fin L} (h1 : m ≤ j.1)
    (h2 : j.1 + m < L) :
    (x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ))) ^ T ≤ 4 * m * (pathMat L x y ^ T) j j := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcos : 0 ≤ Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) := by
    have h3 := angle_mem hm (u := 1) (by linarith only [hm']) hm'
    rw [mul_one] at h3
    exact Real.cos_nonneg_of_mem_Icc ⟨h3.1, h3.2⟩
  have hl0 : 0 ≤ x + 2 * y * Real.cos (Real.pi / ((2 * m : ℕ) : ℝ)) :=
    add_nonneg hx0 (mul_nonneg (mul_nonneg zero_le_two hy) hcos)
  have hM : ∀ i k : Fin L, 0 ≤ pathMat L x y i k := pathMat_nonneg hx0 hy
  have hd : 1 / 2 ≤ pathMat L x y j j := by
    rw [pathMat_self]
    exact hx
  have hcs : ∀ k : Fin L, k ∉ (univ.filter fun k : Fin L => j.1 < k.1 + m ∧ k.1 < j.1 + m) → bump m j.1 k = 0 :=
    fun k hk => bump_of_not_mem fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
  have h3 := pow_le_diag (c := bump (L := L) m j.1) hM (pathMat_transpose L x y) hl0 hl (mul_bump_le hm hx0 hy h1 h2)
    (fun k => (bump_nonneg_le_one m j.1 k).2) hcs (bump_self hm j) hd T
  have hc : (((univ.filter fun k : Fin L => j.1 < k.1 + m ∧ k.1 < j.1 + m).card : ℕ) : ℝ) ≤ 2 * m := by
    exact_mod_cast card_bump_support_le (L := L) m j.1
  refine h3.trans ?_
  calc _ ≤ 2 * (2 * (m : ℝ)) * (pathMat L x y ^ T) j j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc zero_le_two) (pow_entry_nonneg hM T j j)
    _ = 4 * m * (pathMat L x y ^ T) j j := by ring

end StrongDesign.SlowestGraphWeak

end
