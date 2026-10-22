import ExactEntropy.EulerMaclaurin
import Mathlib.Data.Nat.Choose.Sum
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# Rate note 2, Lemma 4.3: exponential polynomials vanishing to third order (l. 345–365)

An exponential polynomial is a list of terms `⟨c, a, b, al, be⟩` (`c ∈ ℚ`, `a b ∈ ℕ`, `al be ∈ ℤ`) standing
for `h(ξ, ι) = Σ c ξ^a ι^b e^{ξ(al + be ι)}` (`eval`). All the bookkeeping is computable over `ℚ`
(`coeff`, `majorant`, `const`, `check`), so that the per-piece facts of Lemma 4.4 are closed by
`decide +kernel` (see `O3Data.lean`: the 81-term piece takes ~20 s).

* `coeff l i j` — the Taylor coefficient `h_{ij} = Σ_l c_l C(i−a_l, j−b_l) al_l^{i−a_l−j+b_l} be_l^{j−b_l}/(i−a_l)!`
  over the terms with `0 ≤ j − b_l ≤ i − a_l`;
* `majorant l` — the same terms with `|c|, |al|, |be|` (coefficients `M_{ij} ≥ |h_{ij}|`);
* `expUB K r = Σ_{n≤K} rⁿ/n! + 3r^{K+1}/(K+1)!` (`≥ e^r` for `0 ≤ r ≤ 1`), `Mbar K ρ l ≥ M(ρ, ρ)`;
* `const k N K ρ l = Σ_{3+k ≤ i+j ≤ N, i ≥ k} |h_{ij}| ρ^{i+j−3−k} + ρ^{−3−k}(Mbar − Σ_{i+j≤N} M_{ij}ρ^{i+j})`
  (the note's `C`, with `M(ρ,ρ)` replaced by the rational upper bound `Mbar`, l. 400–402);
* `Vanishes k l`: `h_{ij} = 0` whenever `i + j ≤ 2 + k` or `i < k`; `vanishB` its finite Boolean test
  (the column `i = 0` only sees terms with `a = 0`, `b = j`, l. 397–399);
* `check k N K ρ Cf l = vanishB && radB && const ≤ Cf` (Boolean, decidable by kernel evaluation).

Main statements: `hasSum_eval` (the double power series, l. 360), `abs_coeff_le`, `exp_le_expUB`,
`eval_majorant_le`, `monomial_le` (`ξ^iι^j ≤ ξ^k(ξ+ι)³ρ^{i+j−3−k}`), `check_spec`, and
**`abs_eval_le`** (Lemma 4.3): `|h(ξ,ι)| ≤ C ξ^k (ξ+ι)³` for `ξ, ι ≥ 0`, `ξ + ι ≤ ρ`.
-/

open Real Finset

noncomputable section

namespace Rate2.ExpPoly

/-- one term `c ξ^a ι^b e^{ξ(al + be·ι)}` -/
structure Term where
  c : ℚ
  a : ℕ
  b : ℕ
  al : ℤ
  be : ℤ

/-- value of a term -/
def Term.eval (T : Term) (ξ ι : ℝ) : ℝ :=
  (T.c : ℝ) * ξ ^ T.a * ι ^ T.b * Real.exp (ξ * ((T.al : ℝ) + (T.be : ℝ) * ι))

/-- value of an exponential polynomial -/
def eval (l : List Term) (ξ ι : ℝ) : ℝ := (l.map fun T => T.eval ξ ι).sum

/-- Taylor coefficient of `ξ^i ι^j` in a term -/
def Term.coeff (T : Term) (i j : ℕ) : ℚ :=
  if T.a ≤ i ∧ T.b ≤ j ∧ j - T.b ≤ i - T.a then
    T.c * (Nat.choose (i - T.a) (j - T.b) : ℚ) * (T.al : ℚ) ^ (i - T.a - (j - T.b))
      * (T.be : ℚ) ^ (j - T.b) / ((i - T.a).factorial : ℚ)
  else 0

/-- Taylor coefficient `h_{ij}` -/
def coeff (l : List Term) (i j : ℕ) : ℚ := (l.map fun T => T.coeff i j).sum

/-- `|c|, |al|, |be|` -/
def Term.abs (T : Term) : Term := ⟨|T.c|, T.a, T.b, |T.al|, |T.be|⟩

/-- the majorant `M(ξ,ι) = Σ |c| ξ^a ι^b e^{ξ(|al| + |be| ι)}` -/
def majorant (l : List Term) : List Term := l.map Term.abs

/-- the index pairs `(i, j)` with `i + j ≤ N` -/
def pairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).flatMap fun s => (List.range (s + 1)).map fun i => (i, s - i)

/-- `Σ_{3+k ≤ i+j ≤ N, i ≥ k} |h_{ij}| ρ^{i+j−3−k}` -/
def exactPart (k N : ℕ) (ρ : ℚ) (l : List Term) : ℚ :=
  (((pairs N).filter fun p => 3 + k ≤ p.1 + p.2 ∧ k ≤ p.1).map
    fun p => |coeff l p.1 p.2| * ρ ^ (p.1 + p.2 - 3 - k)).sum

/-- `Σ_{i+j ≤ N} M_{ij} ρ^{i+j}` -/
def partSum (N : ℕ) (ρ : ℚ) (l : List Term) : ℚ :=
  ((pairs N).map fun p => coeff (majorant l) p.1 p.2 * ρ ^ (p.1 + p.2)).sum

/-- `Σ_{n ≤ K} rⁿ/n! + 3 r^{K+1}/(K+1)!` -/
def expUB (K : ℕ) (r : ℚ) : ℚ :=
  ((List.range (K + 1)).map fun n => r ^ n / (n.factorial : ℚ)).sum
    + 3 * r ^ (K + 1) / ((K + 1).factorial : ℚ)

/-- rational upper bound for `M(ρ, ρ)` -/
def Mbar (K : ℕ) (ρ : ℚ) (l : List Term) : ℚ :=
  (l.map fun T => |T.c| * ρ ^ (T.a + T.b) * expUB K (ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ))).sum

/-- the constant `C` of Lemma 4.3 -/
def const (k N K : ℕ) (ρ : ℚ) (l : List Term) : ℚ :=
  exactPart k N ρ l + (Mbar K ρ l - partSum N ρ l) / ρ ^ (3 + k)

/-- the vanishing hypothesis of Lemma 4.3 -/
def Vanishes (k : ℕ) (l : List Term) : Prop :=
  ∀ i j : ℕ, (i + j ≤ 2 + k ∨ i < k) → coeff l i j = 0

/-- finite test for `Vanishes` (`k ≤ 1`): all `i + j ≤ 2 + k`, and for `k = 1` the column `i = 0` at the
`b`-values of the terms -/
def vanishB (k : ℕ) (l : List Term) : Bool :=
  ((pairs (2 + k)).all fun p => coeff l p.1 p.2 == 0)
    && (k == 0 || (l.map Term.b).all fun j => coeff l 0 j == 0)

/-- `ρ(|al| + |be|ρ) ≤ 1` for all terms (so that `expUB` applies) -/
def radB (ρ : ℚ) (l : List Term) : Bool :=
  l.all fun T => decide (ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ) ≤ 1)

/-- the per-piece computation of Lemma 4.4 (ii)–(iii) -/
def check (k N K : ℕ) (ρ Cf : ℚ) (l : List Term) : Bool :=
  vanishB k l && radB ρ l && decide (const k N K ρ l ≤ Cf)

/-! ## Lemma 4.3 -/

theorem mem_pairs {N : ℕ} {p : ℕ × ℕ} : p ∈ pairs N ↔ p.1 + p.2 ≤ N := by
  obtain ⟨i, j⟩ := p
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, i', hi', rfl, rfl⟩
    omega
  · intro h
    exact ⟨i + j, by omega, i, by omega, rfl, by omega⟩

theorem nodup_pairs (N : ℕ) : (pairs N).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · apply List.Nodup.map _ List.nodup_range
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := N + 1))
    intro a b hab p hpa hpb
    simp only [List.mem_map, List.mem_range] at hpa hpb
    obtain ⟨i, hi, rfl⟩ := hpa
    obtain ⟨i', hi', h'⟩ := hpb
    simp only [Prod.mk.injEq] at h'
    omega

theorem list_sum_filter {α : Type*} (L : List α) (Q : α → Bool) (g : α → ℚ) :
    ((L.filter Q).map g).sum = (L.map fun p => if Q p then g p else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases hx : Q x
    · simp [hx, ih]
    · simp [hx, ih]

theorem list_sum_cast {α : Type*} (L : List α) (g : α → ℚ) :
    (((L.map g).sum : ℚ) : ℝ) = (L.map fun p => (g p : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

/-- the double power series of one term (exponential series and binomial theorem) -/
theorem Term.hasSum (T : Term) (ξ ι : ℝ) :
    HasSum (fun p : ℕ × ℕ => (T.coeff p.1 p.2 : ℝ) * ξ ^ p.1 * ι ^ p.2) (T.eval ξ ι) := by
  set α : ℝ := (T.al : ℝ) with hα
  set β : ℝ := (T.be : ℝ) with hβ
  have h1 := EulerMaclaurin.hasSum_exp_series (ξ * α)
  have h2 := EulerMaclaurin.hasSum_exp_series (ξ * β * ι)
  have hsum : ∀ x : ℝ, Summable fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖ := by
    intro x
    have := Real.summable_pow_div_factorial |x|
    refine this.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hs : Summable fun x : ℕ × ℕ =>
      (ξ * α) ^ x.1 / (x.1.factorial : ℝ) * ((ξ * β * ι) ^ x.2 / (x.2.factorial : ℝ)) :=
    summable_mul_of_summable_norm (f := fun n : ℕ => (ξ * α) ^ n / (n.factorial : ℝ))
      (g := fun n : ℕ => (ξ * β * ι) ^ n / (n.factorial : ℝ)) (hsum _) (hsum _)
  have h3 := (h1.mul h2 hs).mul_left ((T.c : ℝ) * ξ ^ T.a * ι ^ T.b)
  have hg : Function.Injective (fun x : ℕ × ℕ => (x.1 + x.2 + T.a, x.2 + T.b)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    ext <;> omega
  rw [← hg.hasSum_iff]
  · convert h3 using 1
    · funext x
      obtain ⟨p, q⟩ := x
      have hc : T.coeff (p + q + T.a) (q + T.b) = T.c * (T.al : ℚ) ^ p * (T.be : ℚ) ^ q
          / ((p.factorial : ℚ) * (q.factorial : ℚ)) := by
        unfold Term.coeff
        rw [ite_eq_left (show T.a ≤ p + q + T.a ∧ T.b ≤ q + T.b ∧ q + T.b - T.b ≤ p + q + T.a - T.a by omega)]
        have e1 : p + q + T.a - T.a = p + q := by omega
        have e2 : q + T.b - T.b = q := by omega
        have e3 : p + q - q = p := by omega
        rw [e1, e2, e3]
        have hf := Nat.add_choose_mul_factorial_mul_factorial p q
        have hpq : ((p + q).factorial : ℚ) = ((p + q).choose q : ℚ) * p.factorial * q.factorial := by
          exact_mod_cast hf.symm
        rw [hpq]
        have : ((p + q).choose q : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have := Nat.factorial_ne_zero p
        have := Nat.factorial_ne_zero q
        field_simp
      simp only [Function.comp_apply, hc]
      push_cast
      have := Nat.factorial_ne_zero p
      have := Nat.factorial_ne_zero q
      field_simp
      ring
    · unfold Term.eval
      rw [← Real.exp_add]
      congr 2
      simp only [hα, hβ]
      ring
  · intro x hx
    obtain ⟨i, j⟩ := x
    have : ¬ (T.a ≤ i ∧ T.b ≤ j ∧ j - T.b ≤ i - T.a) := by
      rintro ⟨ha, hb, hc⟩
      exact hx ⟨(i - T.a - (j - T.b), j - T.b), by simp only [Prod.mk.injEq]; omega⟩
    rw [Term.coeff, ite_eq_right this]
    simp

/-- the double power series of `h` (l. 360) -/
theorem hasSum_eval (l : List Term) (ξ ι : ℝ) :
    HasSum (fun p : ℕ × ℕ => (coeff l p.1 p.2 : ℝ) * ξ ^ p.1 * ι ^ p.2) (eval l ξ ι) := by
  induction l with
  | nil => simp [coeff, eval, hasSum_zero]
  | cons T l ih =>
    have h := (T.hasSum ξ ι).add ih
    simp only [coeff, eval, List.map_cons, List.sum_cons] at h ⊢
    convert h using 1
    funext p
    push_cast
    ring

/-- `|h_{ij}| ≤ M_{ij}` (triangle inequality) -/
theorem abs_coeff_le (l : List Term) (i j : ℕ) : |coeff l i j| ≤ coeff (majorant l) i j := by
  have hT : ∀ T : Term, |T.coeff i j| ≤ T.abs.coeff i j := by
    intro T
    unfold Term.coeff Term.abs
    dsimp only
    split_ifs with h
    · rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
      push_cast
      exact le_rfl
    · simp
  induction l with
  | nil => simp [coeff, majorant]
  | cons T l ih =>
    simp only [coeff, majorant, List.map_cons, List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (add_le_add (hT T) ih)

/-- `e^r ≤ expUB K r` for `0 ≤ r ≤ 1` (`Real.exp_bound` with `n = K + 1`: `(K+2)/((K+1)!(K+1)) ≤ 3/(K+1)!`) -/
theorem exp_le_expUB (K : ℕ) {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Real.exp r ≤ (expUB K r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast h1
  have hb := Real.exp_bound' hr0 hr1 (n := K + 1) (by omega)
  have hlist : ∀ n : ℕ, ((((List.range n).map fun m => r ^ m / (m.factorial : ℚ)).sum : ℚ) : ℝ)
      = ∑ m ∈ Finset.range n, (r : ℝ) ^ m / (m.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Rat.cast_add, ih]
      simp
  unfold expUB
  rw [Rat.cast_add, hlist]
  refine hb.trans (add_le_add_right ?_ _)
  have hF : (0 : ℝ) < ((K + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp : 0 ≤ (r : ℝ) ^ (K + 1) := by positivity
  push_cast
  rw [div_le_div_iff₀ (by positivity) hF]
  have := mul_nonneg (mul_nonneg hp hF.le) (Nat.cast_nonneg (α := ℝ) K)
  nlinarith

/-- `M(ρ, ρ) ≤ Mbar` -/
theorem eval_majorant_le (K : ℕ) (l : List Term) {ρ : ℚ} (hρ : 0 ≤ ρ)
    (hr : ∀ T ∈ l, ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ) ≤ 1) :
    eval (majorant l) ρ ρ ≤ (Mbar K ρ l : ℝ) := by
  induction l with
  | nil => simp [eval, majorant, Mbar]
  | cons T l ih =>
    have hT := hr T (by simp)
    have ih := ih (fun T' h => hr T' (by simp [h]))
    simp only [eval, majorant, Mbar, List.map_cons, List.sum_cons] at ih ⊢
    rw [Rat.cast_add]
    refine add_le_add ?_ ih
    have he := exp_le_expUB K (r := ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ)) (by positivity) hT
    unfold Term.eval Term.abs
    dsimp only
    push_cast at he ⊢
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)

/-- `ξ^iι^j ≤ ξ^k(ξ+ι)³ρ^{i+j−3−k}` for `i ≥ k`, `i + j ≥ 3 + k`, `ξ, ι ≥ 0`, `ξ + ι ≤ ρ` (l. 362) -/
theorem monomial_le {ξ ι ρ : ℝ} (k i j : ℕ) (hki : k ≤ i) (h3 : 3 + k ≤ i + j) (hξ : 0 ≤ ξ)
    (hι : 0 ≤ ι) (hs : ξ + ι ≤ ρ) :
    ξ ^ i * ι ^ j ≤ ξ ^ k * (ξ + ι) ^ 3 * ρ ^ (i + j - 3 - k) := by
  have hs0 : 0 ≤ ξ + ι := by linarith
  have e1 : ξ ^ i = ξ ^ k * ξ ^ (i - k) := by rw [← pow_add]; congr 1; omega
  have e2 : (ξ + ι) ^ (i - k) * (ξ + ι) ^ j = (ξ + ι) ^ 3 * (ξ + ι) ^ (i + j - 3 - k) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h1 : ξ ^ (i - k) ≤ (ξ + ι) ^ (i - k) := pow_le_pow_left₀ hξ (by linarith) _
  have h2 : ι ^ j ≤ (ξ + ι) ^ j := pow_le_pow_left₀ hι (by linarith) _
  have h3 : (ξ + ι) ^ (i + j - 3 - k) ≤ ρ ^ (i + j - 3 - k) := pow_le_pow_left₀ hs0 hs _
  calc ξ ^ i * ι ^ j = ξ ^ k * (ξ ^ (i - k) * ι ^ j) := by rw [e1]; ring
    _ ≤ ξ ^ k * ((ξ + ι) ^ (i - k) * (ξ + ι) ^ j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ξ ^ k * (ξ + ι) ^ 3 * (ξ + ι) ^ (i + j - 3 - k) := by rw [e2]; ring
    _ ≤ ξ ^ k * (ξ + ι) ^ 3 * ρ ^ (i + j - 3 - k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- the Boolean check gives the hypotheses of Lemma 4.3 and `C ≤ C_F` -/
theorem check_spec {k N K : ℕ} {ρ Cf : ℚ} {l : List Term} (hk : k ≤ 1)
    (h : check k N K ρ Cf l = true) :
    Vanishes k l ∧ (∀ T ∈ l, ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ) ≤ 1) ∧ const k N K ρ l ≤ Cf := by
  simp only [check, vanishB, radB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨hA, hB⟩, hR⟩, hC⟩ := h
  refine ⟨?_, hR, hC⟩
  intro i j hij
  rcases hij with hij | hij
  · exact hA (i, j) (mem_pairs.2 hij)
  · have hi : i = 0 := by omega
    subst hi
    rcases hB with hB | hB
    · omega
    · by_cases hj : j ∈ l.map Term.b
      · exact hB j hj
      · unfold coeff
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hx
        unfold Term.coeff
        rw [ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        exact hj (List.mem_map.2 ⟨T, hT, by omega⟩)

/-- **Lemma 4.3** (exponential polynomials). If `h_{ij} = 0` for `i + j ≤ 2 + k` and for `i < k`, then
`|h(ξ,ι)| ≤ C ξ^k (ξ+ι)³` on `ξ, ι ≥ 0`, `ξ + ι ≤ ρ`, with `C = const k N K ρ l`. Proof (l. 360–364):
`hasSum_eval`; every nonzero term has `i ≥ k`, `i + j ≥ 3 + k`, so `monomial_le`; split the sum at
`N` and bound the part `i + j > N` by `ρ^{−3−k} Σ_{i+j>N} M_{ij}ρ^{i+j} = ρ^{−3−k}(M(ρ,ρ) − Σ_{i+j≤N}
M_{ij}ρ^{i+j})` (`abs_coeff_le`, `hasSum_eval` for the majorant at `(ρ, ρ)`, `eval_majorant_le`). -/
theorem abs_eval_le {l : List Term} {k : ℕ} (hk : k ≤ 1) (N K : ℕ) (hN : 2 + k ≤ N) {ρ : ℚ}
    (hρ : 0 < ρ) (hv : Vanishes k l) (hr : ∀ T ∈ l, ρ * (|(T.al : ℚ)| + |(T.be : ℚ)| * ρ) ≤ 1)
    {ξ ι : ℝ} (hξ : 0 ≤ ξ) (hι : 0 ≤ ι) (hs : ξ + ι ≤ ρ) :
    |eval l ξ ι| ≤ (const k N K ρ l : ℝ) * ξ ^ k * (ξ + ι) ^ 3 := by
  classical
  set S : ℝ := ξ ^ k * (ξ + ι) ^ 3 with hS
  have hS0 : 0 ≤ S := by positivity
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  set P : Finset (ℕ × ℕ) := (pairs N).toFinset with hP
  set h : ℕ × ℕ → ℝ := fun p => (coeff l p.1 p.2 : ℝ) with hh
  set M : ℕ × ℕ → ℝ := fun p => (coeff (majorant l) p.1 p.2 : ℝ) with hM
  have hhM : ∀ p, |h p| ≤ M p := fun p => by
    simp only [hh, hM]; exact_mod_cast abs_coeff_le l p.1 p.2
  have hM0 : ∀ p, 0 ≤ M p := fun p => (abs_nonneg _).trans (hhM p)
  have hf := hasSum_eval l ξ ι
  have hMs : HasSum (fun p : ℕ × ℕ => M p * (ρ : ℝ) ^ (p.1 + p.2)) (eval (majorant l) ρ ρ) := by
    convert hasSum_eval (majorant l) ρ ρ using 1
    funext p
    simp only [hM]
    rw [pow_add]
    ring
  set e : ℕ × ℕ → ℝ := fun p =>
    if 3 + k ≤ p.1 + p.2 ∧ k ≤ p.1 then |h p| * (ρ : ℝ) ^ (p.1 + p.2 - 3 - k) else 0 with he
  have he0 : ∀ p, 0 ≤ e p := fun p => by
    simp only [he]; split_ifs <;> positivity
  set b : ℕ × ℕ → ℝ := fun p =>
    if p ∈ P then e p * S else M p * (ρ : ℝ) ^ (p.1 + p.2) * (S / (ρ : ℝ) ^ (3 + k)) with hb
  have hb0 : ∀ p, 0 ≤ b p := fun p => by
    simp only [hb]
    split_ifs
    · exact mul_nonneg (he0 p) hS0
    · exact mul_nonneg (mul_nonneg (hM0 p) (by positivity)) (by positivity)
  set B : ℝ := (∑ p ∈ P, e p * S)
    + (eval (majorant l) ρ ρ - ∑ p ∈ P, M p * (ρ : ℝ) ^ (p.1 + p.2)) * (S / (ρ : ℝ) ^ (3 + k)) with hB
  have hbs : HasSum b B := by
    have h1 : HasSum (fun p : ℕ × ℕ => if p ∈ P then e p * S else 0)
        (∑ p ∈ P, if p ∈ P then e p * S else 0) :=
      hasSum_sum_of_ne_finset_zero (fun p hp => ite_eq_right hp)
    have h2 : HasSum (fun p : ℕ × ℕ => if p ∈ P then M p * (ρ : ℝ) ^ (p.1 + p.2) else 0)
        (∑ p ∈ P, if p ∈ P then M p * (ρ : ℝ) ^ (p.1 + p.2) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun p hp => ite_eq_right hp)
    have h3 := h1.add ((hMs.sub h2).mul_right (S / (ρ : ℝ) ^ (3 + k)))
    have hs1 : (∑ p ∈ P, if p ∈ P then e p * S else 0) = ∑ p ∈ P, e p * S :=
      Finset.sum_congr rfl fun p hp => ite_eq_left hp
    have hs2 : (∑ p ∈ P, if p ∈ P then M p * (ρ : ℝ) ^ (p.1 + p.2) else 0)
        = ∑ p ∈ P, M p * (ρ : ℝ) ^ (p.1 + p.2) :=
      Finset.sum_congr rfl fun p hp => ite_eq_left hp
    rw [hs1, hs2] at h3
    convert h3 using 1
    funext p
    simp only [hb]
    split_ifs <;> ring
  -- pointwise bound
  have hfb : ∀ p : ℕ × ℕ, |(coeff l p.1 p.2 : ℝ) * ξ ^ p.1 * ι ^ p.2| ≤ b p := by
    rintro ⟨i, j⟩
    by_cases hz : i + j ≤ 2 + k ∨ i < k
    · simp only
      rw [hv i j hz]
      simpa using hb0 (i, j)
    · push Not at hz
      have hmono := monomial_le (ρ := (ρ : ℝ)) k i j hz.2 (by omega) hξ hι hs
      have habs : |(coeff l i j : ℝ) * ξ ^ i * ι ^ j| = |h (i, j)| * (ξ ^ i * ι ^ j) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (show 0 ≤ ξ ^ i * ι ^ j by positivity)]
      simp only
      rw [habs]
      by_cases hp : (i, j) ∈ P
      · simp only [hb, he, ite_eq_left hp, ite_eq_left (show 3 + k ≤ i + j ∧ k ≤ i by omega)]
        calc |h (i, j)| * (ξ ^ i * ι ^ j) ≤ |h (i, j)| * (S * (ρ : ℝ) ^ (i + j - 3 - k)) :=
              mul_le_mul_of_nonneg_left hmono (abs_nonneg _)
          _ = _ := by ring
      · simp only [hb, ite_eq_right hp]
        have hpow : (ρ : ℝ) ^ (i + j) = (ρ : ℝ) ^ (3 + k) * (ρ : ℝ) ^ (i + j - 3 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have hρk : (ρ : ℝ) ^ (3 + k) ≠ 0 := by positivity
        calc |h (i, j)| * (ξ ^ i * ι ^ j) ≤ M (i, j) * (S * (ρ : ℝ) ^ (i + j - 3 - k)) :=
              mul_le_mul (hhM _) hmono (by positivity) (hM0 _)
          _ = _ := by field_simp
  have hup : eval l ξ ι ≤ B := hasSum_le (fun p => (le_abs_self _).trans (hfb p)) hf hbs
  have hlo : -eval l ξ ι ≤ B := hasSum_le (fun p => (neg_le_abs _).trans (hfb p)) hf.neg hbs
  have hB' : B ≤ (const k N K ρ l : ℝ) * ξ ^ k * (ξ + ι) ^ 3 := by
    have hEP : ((exactPart k N ρ l : ℚ) : ℝ) = ∑ p ∈ P, e p := by
      unfold exactPart
      rw [list_sum_filter, list_sum_cast, hP, List.sum_toFinset _ (nodup_pairs N)]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [he, hh]
      split_ifs with h1 h2 h2
      · push_cast; rfl
      · exact absurd (by simpa using h1) h2
      · exact absurd (by simpa using h2) h1
      · simp
    have hPS : ((partSum N ρ l : ℚ) : ℝ) = ∑ p ∈ P, M p * (ρ : ℝ) ^ (p.1 + p.2) := by
      unfold partSum
      rw [list_sum_cast, hP, List.sum_toFinset _ (nodup_pairs N)]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [hM]
      push_cast
      rfl
    have hMev := eval_majorant_le K l hρ.le hr
    have hc : (const k N K ρ l : ℝ) * ξ ^ k * (ξ + ι) ^ 3
        = (∑ p ∈ P, e p) * S
          + (((Mbar K ρ l : ℚ) : ℝ) - ∑ p ∈ P, M p * (ρ : ℝ) ^ (p.1 + p.2)) * (S / (ρ : ℝ) ^ (3 + k)) := by
      unfold const
      rw [Rat.cast_add, Rat.cast_div, Rat.cast_sub, hEP, hPS, Rat.cast_pow, hS]
      ring
    rw [hc, hB, Finset.sum_mul]
    gcongr
  rw [abs_le]
  constructor <;> linarith

end Rate2.ExpPoly
