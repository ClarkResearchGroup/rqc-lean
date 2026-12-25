import RqcLean.Entropy.Pinching.Family
import Designs.CutBounds.SwapOperators
import Designs.Graphs.CutClasses

/-!
# Lower bound for `k = 2` designs from many disjoint cuts

Input `|0…0⟩` on two copies of the register, measurement of
the swaps of the two copies of every single site, outcome a set `D` of sites with sign `−1`. The statistic is
`∑ᵢ chiB (B i) D` for disjoint sets `B i` with few boundary edges. Its variance is `O(r)` for `r` sets, under the
circuit for every number of gates (`ScaleChain.signOp_variance_le`) and under Haar, while its means differ by at least
`r (1 − λ) min (1 − |∂B i|/E)^T`.

## Main results

* `manyCuts_lower`: if `T` gates on random edges of `G` have sector-`(2, 0)` error at most `1/4` and
  there are `r` disjoint nonempty proper sets of sites with at most `b` boundary edges each, then
  `T ≥ (E/(4b)) (log r − 9)`.
* `lowDegree_lower`: the case of one-site sets. If every site of `F` has degree at most `d`, then
  `T ≥ (E/(4d)) (log |F| − 9)`; `lowDegree_lower_maxDeg` for `F` the set of all sites.
* `classes_log_le`: `(E/κ) log r_κ ≤ 16 T + 10 E/κ` for the number `r_κ` of classes at cut level `κ`.
-/

open Matrix StrongDesign
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open ScaleChain SetChain

variable {n q : ℕ}

/-! ## The site swap test -/

theorem wallOp_mul_wallOp (S T : Finset (Fin n)) :
    wallOp (q := q) Sᶜ * wallOp Tᶜ = wallOp (symmDiff S T)ᶜ := by
  ext x y
  rw [wallOp_mul_apply, wallOp, Matrix.of_apply, wallOp, Matrix.of_apply]
  have : wallPerm Tᶜ (wallPerm Sᶜ x) = wallPerm (symmDiff S T)ᶜ x := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i k
    by_cases h : k ∈ S <;> by_cases h' : k ∈ T <;> simp [wallPerm, h, h']
  rw [this]

theorem wallOp_univ : wallOp (q := q) (Finset.univ : Finset (Fin n)) = 1 := by
  have h := wallOp_mul_wallOp (q := q) (∅ : Finset (Fin n)) ∅
  rw [symmDiff_self, Finset.bot_eq_empty, Finset.compl_empty, wallOp_mul_self] at h
  exact h.symm

/-- The projection onto the antisymmetric subspace of the two copies of the site `x`. -/
def siteAnti (q : ℕ) (x : Fin n) : Matrix (Two n q) (Two n q) ℂ := (1 / 2 : ℂ) • (1 - wallOp {x}ᶜ)

theorem isProjFamily_siteAnti : Rqc.IsProjFamily (siteAnti (n := n) q) where
  herm x := by
    rw [siteAnti, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, wallOp_conjTranspose]
    simp
  idem x := by
    rw [siteAnti, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      wallOp_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      show (1 - wallOp {x}ᶜ - (wallOp {x}ᶜ - 1) : Matrix (Two n q) (Two n q) ℂ) = (2 : ℂ) • (1 - wallOp {x}ᶜ) by
        rw [two_smul]; abel, smul_smul]
    norm_num
  comm x y := by
    have h : Commute (wallOp (q := q) {x}ᶜ) (wallOp {y}ᶜ) := by
      rw [commute_iff_eq, wallOp_mul_wallOp, wallOp_mul_wallOp, symmDiff_comm]
    exact ((((Commute.one_left _).sub_left (((Commute.one_right _).sub_right h))).smul_left _).smul_right _)

/-- The sites with sign `−1` in the pattern `s`. -/
def patSet (s : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun x => s x = true

theorem wallOp_singleton_mul_patProj (x : Fin n) (s : Fin n → Bool) :
    wallOp {x}ᶜ * Rqc.patProj (siteAnti q) s = ((sgn (patSet s) x : ℝ) : ℂ) • Rqc.patProj (siteAnti q) s := by
  have h1 : wallOp {x}ᶜ = 1 - (2 : ℂ) • siteAnti q x := by
    rw [siteAnti, smul_smul]
    norm_num
  have h2 := (isProjFamily_siteAnti (n := n) (q := q)).projSel_mul_patProj x s
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  by_cases hs : s x = true
  · rw [hs, Rqc.projSel_true] at h2
    rw [h2, sgn, ite_eq_left (by simp [patSet, hs])]
    push_cast
    module
  · rw [Bool.eq_false_iff.2 hs, Rqc.projSel_false, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at h2
    rw [h2, sgn, ite_eq_right (by simp [patSet, hs])]
    simp

/-- The swap on `B` acts on the pattern projector as the product of the signs over `B`. -/
theorem wallOp_mul_patProj (B : Finset (Fin n)) (s : Fin n → Bool) :
    wallOp Bᶜ * Rqc.patProj (siteAnti q) s = ((chiB B (patSet s) : ℝ) : ℂ) • Rqc.patProj (siteAnti q) s := by
  induction B using Finset.induction_on with
  | empty => rw [Finset.compl_empty, wallOp_univ, Matrix.one_mul]; simp [chiB]
  | insert x B hx ih =>
    have h1 : symmDiff {x} B = insert x B := by
      rw [Finset.insert_eq]
      exact (Finset.disjoint_singleton_left.2 hx).symmDiff_eq_sup
    rw [← h1, ← wallOp_mul_wallOp, Matrix.mul_assoc, ih, Matrix.mul_smul, wallOp_singleton_mul_patProj, smul_smul, h1,
      chiB_insert hx]
    push_cast
    rw [mul_comm]

theorem posSemidef_patProj (s : Fin n → Bool) : (Rqc.patProj (siteAnti (n := n) q) s).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Rqc.patProj (siteAnti (n := n) q) s)
  rwa [isProjFamily_siteAnti.conjTranspose_patProj, isProjFamily_siteAnti.patProj_mul_self] at h

/-- The outcome law of the site swap test on the state `ρ`. -/
def signLaw (ρ : Matrix (Two n q) (Two n q) ℂ) (s : Fin n → Bool) : ℝ :=
  (Rqc.patProj (siteAnti q) s * ρ).trace.re

theorem sum_chiB_signLaw (B : Finset (Fin n)) (ρ : Matrix (Two n q) (Two n q) ℂ) :
    ∑ s, chiB B (patSet s) * signLaw ρ s = (wallOp Bᶜ * ρ).trace.re := by
  have h : ∀ s : Fin n → Bool, chiB B (patSet s) * signLaw ρ s =
      (wallOp Bᶜ * Rqc.patProj (siteAnti q) s * ρ).trace.re := by
    intro s
    rw [wallOp_mul_patProj, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, signLaw]
  rw [Finset.sum_congr rfl fun s _ => h s, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    Rqc.sum_patProj, Matrix.mul_one]

theorem signLaw_nonneg {ρ : Matrix (Two n q) (Two n q) ℂ} (hρ : ρ.PosSemidef) (s : Fin n → Bool) :
    0 ≤ signLaw ρ s := by
  have h1 : (Rqc.patProj (siteAnti q) s * ρ).trace =
      (Rqc.patProj (siteAnti q) s * ρ * (Rqc.patProj (siteAnti q) s)ᴴ).trace := by
    rw [Matrix.trace_mul_comm _ (Rqc.patProj (siteAnti q) s)ᴴ, isProjFamily_siteAnti.conjTranspose_patProj,
      ← Matrix.mul_assoc, isProjFamily_siteAnti.patProj_mul_self]
  rw [signLaw, h1]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem sum_signLaw {ρ : Matrix (Two n q) (Two n q) ℂ} (hρ : ρ.trace = 1) : ∑ s, signLaw ρ s = 1 := by
  have h := sum_chiB_signLaw ∅ ρ
  rw [Finset.compl_empty, wallOp_univ, Matrix.one_mul, hρ, Complex.one_re] at h
  simpa [chiB] using h

/-! ### The input state -/

section Input

variable [NeZero q]

/-- `|0…0⟩` on both copies. -/
def zeroTwo (n q : ℕ) [NeZero q] : Two n q := siteE n q fun _ => (0, 0)

theorem wallPerm_zeroTwo (S : Finset (Fin n)) : wallPerm S (zeroTwo n q) = zeroTwo n q := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext i k
  by_cases h : k ∈ S <;> fin_cases i <;> simp [wallPerm, h, zeroTwo, siteE] <;> rfl

theorem trace_wallOp_zero (S : Finset (Fin n)) : (wallOp S * pure (zeroTwo n q)).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single (zeroTwo n q)]
  · rw [Matrix.diag_apply, wallOp_mul_apply, wallPerm_zeroTwo]
    simp [pure]
  · intro x _ hx
    rw [Matrix.diag_apply, wallOp_mul_apply]
    have h : wallPerm S x ≠ zeroTwo n q := fun h => hx (by
      rw [← wallPerm_wallPerm S x, h, wallPerm_zeroTwo])
    simp [pure, Matrix.diagonal_apply, h]
  · simp

/-- The site swap test. -/
def siteTest (n q : ℕ) [NeZero q] : ParTest n q 2 0 Unit (Fin n → Bool) where
  ρ := pure (zeroTwo n q)
  ρ_psd := posSemidef_pure _
  ρ_trace := trace_pure _
  M := Rqc.patProj (siteAnti q)
  M_psd := posSemidef_patProj
  M_sum := Rqc.sum_patProj _

end Input

/-! ## The two outcome laws -/

theorem chiB_mul_chiB (A B D : Finset (Fin n)) : chiB A D * chiB B D = chiB (symmDiff A B) D := by
  have h : ∀ A : Finset (Fin n), chiB A D = ∏ x, if x ∈ A then sgn D x else 1 := fun A => by
    rw [Finset.prod_ite_mem, Finset.univ_inter, chiB]
  rw [h, h, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, sgn_mul_self]

theorem sq_sum_chiB {ι : Type*} [Fintype ι] (B : ι → Finset (Fin n)) (D : Finset (Fin n)) :
    (∑ i, chiB (B i) D) ^ 2 = ∑ p : ι × ι, chiB (symmDiff (B p.1) (B p.2)) D := by
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => chiB_mul_chiB _ _ _

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

section Laws

variable [NeZero q]

/-- Means of sums of characters under the circuit. -/
theorem circuit_mean {ι : Type*} [Fintype ι] (hq : 2 ≤ q) (hE : 0 < reE G) (B : ι → Finset (Fin n)) (T : ℕ) :
    ∑ s, (∑ i, chiB (B i) (patSet s)) * signLaw (annChanW 2 0 Unit (reW G) T (pure (zeroTwo n q))) s =
      ((signOp G (2 * q / ((q : ℝ) ^ 2 + 1)) (reE G))^[T] fun D => ∑ i, chiB (B i) D) ∅ := by
  rw [iterate_signOp_sum_chiB]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_chiB_signLaw, trace_wallOp_annChanW hq hE _ _ _ fun S => by rw [trace_wallOp_zero, Complex.one_re]]
  simp only [chiB_empty_right]

/-- The variance under the circuit. -/
theorem circuit_variance {ι : Type*} [Fintype ι] (hq : 2 ≤ q) (hE : 0 < reE G) {B : ι → Finset (Fin n)}
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (T : ℕ) :
    ∑ s, (∑ i, chiB (B i) (patSet s)) ^ 2 * signLaw (annChanW 2 0 Unit (reW G) T (pure (zeroTwo n q))) s -
      (∑ s, (∑ i, chiB (B i) (patSet s)) * signLaw (annChanW 2 0 Unit (reW G) T (pure (zeroTwo n q))) s) ^ 2 ≤
      8 * Fintype.card ι / (1 - 2 * q / ((q : ℝ) ^ 2 + 1)) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := signOp_variance_le (G := G) (lam := 2 * q / ((q : ℝ) ^ 2 + 1)) (E := reE G) (by positivity)
    (by rw [div_lt_one (by positivity)]; nlinarith only [hqr]) (by exact_mod_cast hE)
    (by rw [reE_eq_card_edgeFinset]) hB T
  simp only [sq_sum_chiB] at h ⊢
  rw [circuit_mean hq hE, circuit_mean hq hE]
  exact h

/-- Means of characters under Haar. -/
theorem haar_mean (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) :
    ∑ s, chiB B (patSet s) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s = haarSwap n q B.card := by
  rw [sum_chiB_signLaw, trace_wallOp_haarCE hq hn B _ (trace_pure _) (trace_wallOp_zero _)]

end Laws

/-! ### The variance under Haar -/

theorem haarSwap_zero : haarSwap n q 0 = 1 := by
  have : (q : ℝ) ^ n + 1 ≠ 0 := by positivity
  rw [haarSwap, pow_zero, div_one, add_comm, div_self this]

/-- The covariance of two disjoint sets. -/
theorem haarSwap_cov_le (hq : 2 ≤ q) (a b : ℕ) :
    haarSwap n q (a + b) - haarSwap n q a * haarSwap n q b ≤ (q : ℝ) ^ (a + b) / (q : ℝ) ^ n := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hu : (1 : ℝ) ≤ (q : ℝ) ^ a := one_le_pow₀ hq1
  have hv : (1 : ℝ) ≤ (q : ℝ) ^ b := one_le_pow₀ hq1
  have hN : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ hq1
  rw [haarSwap, haarSwap, haarSwap, pow_add]
  generalize (q : ℝ) ^ a = u at *
  generalize (q : ℝ) ^ b = v at *
  generalize (q : ℝ) ^ n = N at *
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : (u * v + N / (u * v)) / (N + 1) - (u + N / u) / (N + 1) * ((v + N / v) / (N + 1)) =
      N * ((u - 1 / u) * (v - 1 / v)) / (N + 1) ^ 2 := by
    field_simp
    ring
  have hu1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu
  have hv1 : 1 / v ≤ 1 := by rw [div_le_one hv0]; exact hv
  have hu2 : 0 < 1 / u := by positivity
  have hv2 : 0 < 1 / v := by positivity
  have h2 : (u - 1 / u) * (v - 1 / v) ≤ u * v :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hu0.le
  rw [h1, div_le_div_iff₀ (by positivity) hN0]
  have h3 : N * N ≤ (N + 1) ^ 2 := by nlinarith only [hN0]
  calc N * ((u - 1 / u) * (v - 1 / v)) * N = (u - 1 / u) * (v - 1 / v) * (N * N) := by ring
    _ ≤ u * v * (N * N) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ u * v * (N + 1) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Two of `r` disjoint nonempty sets have at most `n − r + 2` sites together. -/
theorem card_add_card_add_le {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {i j : ι} (hij : i ≠ j) :
    (B i).card + (B j).card + Fintype.card ι ≤ n + 2 := by
  classical
  have h1 : ∑ k, (B k).card ≤ n := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hB i j hij]
    simpa using Finset.card_le_univ (Finset.univ.biUnion B)
  have h2 : ∀ k, (if k = i then (B i).card - 1 else 0) + (if k = j then (B j).card - 1 else 0) + 1 ≤ (B k).card := by
    intro k
    have h3 := (hne k).card_pos
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, ite_eq_right hij]
      omega
    · by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_right hki, ite_eq_left rfl]
        omega
      · rw [ite_eq_right hki, ite_eq_right hkj]
        omega
  have h3 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k).trans h1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h3
  have h4 := (hne i).card_pos
  have h5 := (hne j).card_pos
  omega

/-- The variance under Haar is at most `5 r`. -/
theorem haar_variance_aux {ι : Type*} [Fintype ι] (hq : 2 ≤ q) {B : ι → Finset (Fin n)}
    (hne : ∀ i, (B i).Nonempty) (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∑ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card - (∑ i, haarSwap n q (B i).card) ^ 2 ≤
      5 * Fintype.card ι := by
  classical
  set r := Fintype.card ι with hr
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : ∀ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card -
      haarSwap n q (B p.1).card * haarSwap n q (B p.2).card ≤ (if p.1 = p.2 then 1 else 0) + 4 / (2 : ℝ) ^ r := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, haarSwap_zero, ite_eq_left rfl]
      have h2 := mul_self_nonneg (haarSwap n q (B i).card)
      have h3 : (0 : ℝ) ≤ 4 / 2 ^ r := by positivity
      dsimp only
      linarith
    · dsimp only
      rw [(hB i j hij).symmDiff_eq_sup, Finset.sup_eq_union, Finset.card_union_of_disjoint (hB i j hij),
        ite_eq_right hij, zero_add]
      refine (haarSwap_cov_le hq _ _).trans ?_
      have hc := card_add_card_add_le hne hB hij
      have hr2 : 2 ≤ r := by
        rw [hr]
        exact Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr2
      rw [div_le_div_iff₀ (by positivity) (by positivity), hm, pow_add (2 : ℝ) 2 m]
      have h2 : (2 : ℝ) ^ m ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hqr m
      have h3 : (q : ℝ) ^ ((B i).card + (B j).card + m) ≤ (q : ℝ) ^ n :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_add _ _ m] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (q : ℝ) ^ ((B i).card + (B j).card) by positivity)
      linarith
  have h2 : (∑ i, haarSwap n q (B i).card) ^ 2 =
      ∑ p : ι × ι, haarSwap n q (B p.1).card * haarSwap n q (B p.2).card := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [h2, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  have h3 : ∑ p : ι × ι, (if p.1 = p.2 then (1 : ℝ) else 0) = r := by
    rw [Fintype.sum_prod_type]
    simp [hr]
  have h4 : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, ← hr]
  push_cast
  have h5 : (r : ℝ) * r * (4 / 2 ^ r) ≤ 4 * r := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) r)
    linarith
  linarith

/-! ### The difference of the means -/

/-- `Qe` keeps at least the fraction `1 − |∂A|/E` of the value at `A`. -/
theorem pow_mul_le_iterate_Qe {lam E : ℝ} (hlam0 : 0 ≤ lam) (hE : 0 < E) (hEG : (G.edgeFinset.card : ℝ) = E)
    {f : Finset (Fin n) → ℝ} (hf : ∀ A, 0 ≤ f A) (T : ℕ) (A : Finset (Fin n)) :
    (1 - ((bd G A).card : ℝ) / E) ^ T * f A ≤ (Qe G lam E)^[T] f A := by
  have hB : ((bd G A).card : ℝ) / E ≤ 1 := by
    rw [div_le_one hE, ← hEG]
    exact_mod_cast card_bd_le G A
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply', Qe, pow_succ', mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hB)
    have h2 : 0 ≤ lam / (2 * E) * ∑ p ∈ bd G A, ((Qe G lam E)^[T] f (A.erase p.1) +
        (Qe G lam E)^[T] f (insert p.2 A)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ =>
        add_nonneg (iterate_Qe_nonneg hlam0 hE hEG T hf _) (iterate_Qe_nonneg hlam0 hE hEG T hf _))
    linarith

theorem haarSwap_le_one (hq : 2 ≤ q) {b : ℕ} (hb : b ≤ n) : haarSwap n q b ≤ 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hu : (1 : ℝ) ≤ (q : ℝ) ^ b := one_le_pow₀ hq1
  have huN : (q : ℝ) ^ b ≤ (q : ℝ) ^ n := pow_le_pow_right₀ hq1 hb
  rw [haarSwap, div_le_one (by positivity)]
  have h : (q : ℝ) ^ n / (q : ℝ) ^ b ≤ (q : ℝ) ^ n + 1 - (q : ℝ) ^ b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 huN)]
  linarith

/-- The Haar mean of the swap on a nonempty proper set is at most `2q/(q²+1)`. -/
theorem haarSwap_le (hq : 2 ≤ q) {b : ℕ} (hb : 1 ≤ b) (hbn : b < n) :
    haarSwap n q b ≤ 2 * q / ((q : ℝ) ^ 2 + 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hu : (q : ℝ) ≤ (q : ℝ) ^ b := le_self_pow₀ hq1 (by omega)
  have huN : (q : ℝ) ^ b * q ≤ (q : ℝ) ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hq1 (by omega)
  rw [haarSwap]
  generalize (q : ℝ) ^ b = u at *
  generalize (q : ℝ) ^ n = N at *
  generalize (q : ℝ) = Q at *
  have hQ0 : 0 < Q := by linarith
  have hu0 : 0 < u := by linarith
  have hQN : Q ^ 2 ≤ N := by nlinarith only [mul_le_mul_of_nonneg_right hu hQ0.le, huN]
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hQN
  have h1 : u + N / u ≤ Q + N / Q := by
    have h2 : Q + N / Q - (u + N / u) = (u - Q) * (N - u * Q) / (u * Q) := by
      field_simp
      ring
    have h3 : 0 ≤ (u - Q) * (N - u * Q) / (u * Q) :=
      div_nonneg (mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 huN)) (by positivity)
    linarith
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
  have h4 : (Q + N / Q) / (N + 1) = (Q ^ 2 + N) / (Q * (N + 1)) := by field_simp
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.2 hQN) (show 0 ≤ Q ^ 2 - 1 by nlinarith only [hqr])]

/-- The Haar means are invariant under `Qe`. -/
theorem iterate_Qe_haarSwap (hq : 2 ≤ q) (hn : 1 ≤ n) (hE : 0 < reE G) (T : ℕ) :
    (Qe G (2 * q / ((q : ℝ) ^ 2 + 1)) (reE G))^[T] (fun A => haarSwap n q A.card) =
      fun A => haarSwap n q A.card := by
  have : NeZero q := ⟨by omega⟩
  refine Function.iterate_fixed ?_ T
  funext A
  have h : ∀ B : Finset (Fin n), (wallOp Bᶜ * haarCE 2 0 Unit (pure (zeroTwo n q))).trace.re = haarSwap n q B.card :=
    fun B => trace_wallOp_haarCE hq hn B _ (trace_pure _) (trace_wallOp_zero _)
  have h1 := trace_wallOp_avgGateCEw hq hE A (haarCE 2 0 Unit (pure (zeroTwo n q)))
  have h2 := annChanW_haarCE 2 0 Unit (reW G) (sum_reW hE) 1 (pure (zeroTwo n q))
  rw [annChanW_succ, annChanW_zero] at h2
  rw [h2] at h1
  simp only [h] at h1
  exact h1.symm

/-- The circuit mean of the swap on `B` exceeds the Haar mean by at least `(1 − λ)(1 − |∂B|/E)^T`. -/
theorem mean_diff_ge (hq : 2 ≤ q) (hE : 0 < reE G) {B : Finset (Fin n)} (hne : B.Nonempty) (hnu : B ≠ Finset.univ)
    (T : ℕ) : (1 - 2 * q / ((q : ℝ) ^ 2 + 1)) * (1 - ((bd G B).card : ℝ) / reE G) ^ T ≤
      ((Qe G (2 * q / ((q : ℝ) ^ 2 + 1)) (reE G))^[T] fun _ => 1) B - haarSwap n q B.card := by
  have hB1 := hne.card_pos
  have hBn : B.card < n := by simpa using (Finset.card_lt_iff_ne_univ B).2 hnu
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hEG : (G.edgeFinset.card : ℝ) = reE G := by rw [reE_eq_card_edgeFinset]
  have h1 := pow_mul_le_iterate_Qe (G := G) (lam := 2 * q / ((q : ℝ) ^ 2 + 1)) (by positivity) hEr hEG
    (f := (fun _ => 1) - fun A => haarSwap n q A.card)
    (fun A => sub_nonneg.2 (haarSwap_le_one hq (by simpa using Finset.card_le_univ A))) T B
  rw [← QeL_pow_apply, map_sub, QeL_pow_apply, QeL_pow_apply, iterate_Qe_haarSwap hq (by omega) hE] at h1
  have h2 : ((bd G B).card : ℝ) / reE G ≤ 1 := by
    rw [div_le_one hEr, ← hEG]
    exact_mod_cast card_bd_le G B
  have h3 := haarSwap_le hq hB1 hBn
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.2 h2) T)).trans h1
  simp only [Pi.sub_apply]
  linarith

/-! ## The second-moment comparison -/

/-- Two laws at distance at most `1/4` for which `f` has variance at most `V` have means of `f` at distance at most
`√(4V/3)`. -/
theorem mean_diff_sq_le {Ω : Type*} [Fintype Ω] {P Q : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) (htv : 1 / 2 * ∑ x, |P x - Q x| ≤ 1 / 4) (f : Ω → ℝ) {V : ℝ}
    (hVP : ∑ x, f x ^ 2 * P x - (∑ x, f x * P x) ^ 2 ≤ V) (hVQ : ∑ x, f x ^ 2 * Q x - (∑ x, f x * Q x) ^ 2 ≤ V) :
    3 * (∑ x, f x * P x - ∑ x, f x * Q x) ^ 2 ≤ 4 * V := by
  set a := ∑ x, f x * P x with ha
  set b := ∑ x, f x * Q x with hb
  set c := (a + b) / 2 with hc
  have hsec : ∀ R : Ω → ℝ, ∑ x, R x = 1 →
      ∑ x, (f x - c) ^ 2 * R x = ∑ x, f x ^ 2 * R x - 2 * c * ∑ x, f x * R x + c ^ 2 := by
    intro R hR
    have h : ∀ x, (f x - c) ^ 2 * R x = f x ^ 2 * R x - 2 * c * (f x * R x) + c ^ 2 * R x := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hR, mul_one]
  have hcs : (∑ x, (f x - c) * (P x - Q x)) ^ 2 ≤ (∑ x, |P x - Q x|) * ∑ x, |P x - Q x| * (f x - c) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => abs_nonneg _)
      (fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun x _ => le_of_eq ?_
    rw [mul_pow, ← sq_abs (P x - Q x)]
    ring
  have hdiff : ∑ x, (f x - c) * (P x - Q x) = a - b := by
    have h : ∀ x, (f x - c) * (P x - Q x) = f x * P x - f x * Q x - c * (P x - Q x) := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hP1, hQ1]
    ring
  have hsum : ∑ x, |P x - Q x| * (f x - c) ^ 2 ≤ ∑ x, (f x - c) ^ 2 * P x + ∑ x, (f x - c) ^ 2 * Q x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : |P x - Q x| ≤ P x + Q x := abs_le.2 ⟨by linarith [hP x, hQ x], by linarith [hP x, hQ x]⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (f x - c))
    linarith
  rw [hsec P hP1, hsec Q hQ1, ← ha, ← hb] at hsum
  have hX : 0 ≤ ∑ x, |P x - Q x| * (f x - c) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have h1 : (a - b) ^ 2 ≤ 1 / 2 * ∑ x, |P x - Q x| * (f x - c) ^ 2 := by
    rw [← hdiff]
    exact hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  have h2 : ∑ x, |P x - Q x| * (f x - c) ^ 2 ≤ 2 * V + (a - b) ^ 2 / 2 := by
    refine hsum.trans ?_
    have h3 : a ^ 2 + b ^ 2 - 2 * c * a - 2 * c * b + 2 * c ^ 2 = (a - b) ^ 2 / 2 := by rw [hc]; ring
    linarith
  linarith

/-- The number of sets, if every set has at most half of the edges on its boundary. -/
theorem card_le_of_parErrLe {ι : Type*} [Fintype ι] (hq : 2 ≤ q) (hn : 1 ≤ n) (hE : 0 < reE G) {T : ℕ}
    {B : ι → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty) (hnu : ∀ i, B i ≠ Finset.univ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ i, ρ ≤ (1 - ((bd G (B i)).card : ℝ) / reE G) ^ T)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) : (Fintype.card ι : ℝ) * ρ ^ 2 ≤ 4000 / 3 := by
  have : NeZero q := ⟨by omega⟩
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set lam : ℝ := 2 * q / ((q : ℝ) ^ 2 + 1) with hlam
  have hκ : 1 / 5 ≤ 1 - lam := by
    have : lam ≤ 4 / 5 := by
      rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hqr]
    linarith
  have hlam0 : 0 ≤ lam := by positivity
  set r : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  set P := signLaw (annChanW 2 0 Unit (reW G) T (pure (zeroTwo n q))) with hP
  set Q := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) with hQ
  set f : (Fin n → Bool) → ℝ := fun s => ∑ i, chiB (B i) (patSet s) with hf
  have hw1 := sum_reW hE
  have htv : 1 / 2 * ∑ s, |P s - Q s| ≤ 1 / 4 := by
    have h1 := h Unit (Fin n → Bool) (siteTest n q)
    unfold parErr tv at h1
    simp only [iidLawW_parProb, haarLaw_parProb] at h1
    exact h1
  have hmP : ∑ s, f s * P s = ∑ i, ((Qe G lam (reE G))^[T] fun _ => 1) (B i) := by
    rw [hf, hP, circuit_mean hq hE, iterate_signOp_sum_chiB]
    simp only [chiB_empty_right]
    rfl
  have hmQ : ∑ s, f s * Q s = ∑ i, haarSwap n q (B i).card := by
    simp only [hf, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => haar_mean hq hn (B i)
  have hsQ : ∑ s, f s ^ 2 * Q s = ∑ p : ι × ι, haarSwap n q (symmDiff (B p.1) (B p.2)).card := by
    simp only [hf, sq_sum_chiB, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => haar_mean hq hn _
  have hκ0 : 0 < 1 - lam := by linarith
  have hVQ : ∑ s, f s ^ 2 * Q s - (∑ s, f s * Q s) ^ 2 ≤ 8 * r / (1 - lam) := by
    rw [hsQ, hmQ]
    refine (haar_variance_aux hq hne hdis).trans ?_
    rw [← hr, le_div_iff₀ hκ0]
    nlinarith only [mul_nonneg hr0 hlam0, hr0]
  have h1 := mean_diff_sq_le
    (signLaw_nonneg (posSemidef_annChanW 2 0 Unit _ (reW_nonneg G) T (posSemidef_pure (zeroTwo n q))))
    (signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))))
    (sum_signLaw (by rw [trace_annChanW 2 0 Unit _ hw1, trace_pure]))
    (sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])) htv f
    (circuit_variance hq hE hdis T) hVQ
  have h2 : r * ((1 - lam) * ρ) ≤ ∑ s, f s * P s - ∑ s, f s * Q s := by
    rw [hmP, hmQ, ← Finset.sum_sub_distrib]
    calc r * ((1 - lam) * ρ) = ∑ _i : ι, (1 - lam) * ρ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_left (hρ i) hκ0.le).trans (mean_diff_ge hq hE (hne i) (hnu i) T)
  have h3 := (pow_le_pow_left₀ (by positivity) h2 2).trans (show _ ≤ 4 / 3 * (8 * r / (1 - lam)) by linarith)
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; norm_num
  have h4 : r * ρ ^ 2 * (1 - lam) ^ 3 ≤ 32 / 3 := by
    rw [mul_div_assoc', le_div_iff₀ hκ0] at h3
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  have h5 : (1 / 5 : ℝ) ^ 3 ≤ (1 - lam) ^ 3 := pow_le_pow_left₀ (by norm_num) hκ 3
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ r * ρ ^ 2 by positivity)
  linarith

/-! ## The lower bound from disjoint sets -/

/-- Disjoint sets have at most `2E` boundary edges together. -/
theorem sum_card_bd_le {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : ∑ i, ((bd G (B i)).card : ℝ) ≤ 2 * G.edgeFinset.card := by
  have h1 : ∀ A : Finset (Fin n), ((bd G A).card : ℝ) ≤ ∑ x ∈ A, (deg G x : ℝ) := by
    intro A
    have h := sum_bd G A fun _ _ => 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [h]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [deg, nbr, Finset.card_filter]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun i _ => h1 (B i)).trans ?_
  rw [← Finset.sum_biUnion fun i _ j _ hij => hdis i j hij, ← sum_deg_eq G]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => Nat.cast_nonneg _

/-- At most three of the sets have more than half of the edges on their boundary. -/
theorem card_filter_big_le {ι : Type*} [Fintype ι] (hE : 0 < reE G) {B : ι → Finset (Fin n)}
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    (Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G).card ≤ 3 := by
  by_contra hcon
  have h1 := sum_card_bd_le (G := G) hdis
  rw [← reE_eq_card_edgeFinset] at h1
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  set S := Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G with hS
  have h2 : ∑ _i ∈ S, (reE G : ℝ) / 2 < ∑ i ∈ S, ((bd G (B i)).card : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 (by omega)) fun i hi => ?_
    have h3 := not_le.1 (Finset.mem_filter.1 hi).2
    have h4 : (reE G : ℝ) < 2 * (bd G (B i)).card := by exact_mod_cast h3
    linarith
  have h3 : ∑ i ∈ S, ((bd G (B i)).card : ℝ) ≤ ∑ i, ((bd G (B i)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
  nlinarith only [h1, h2, h3, h4, hEr]

theorem exp_neg_two_mul_le {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : Real.exp (-(2 * w)) ≤ 1 - w := by
  have h1 : 1 + 2 * w ≤ Real.exp (2 * w) := by linarith [Real.add_one_le_exp (2 * w)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith only [mul_nonneg hw0 (sub_nonneg.2 hw)]

/-- **Lower bound from disjoint sets.** If `T` gates have sector-`(2, 0)` error at most `1/4` and there are `r` disjoint
nonempty proper sets of sites with at most `b` boundary edges each, then `T ≥ (E/(4b)) (log r − 9)`. -/
theorem manyCuts_lower (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 0 < reE G) {r b T : ℕ} (hb : 0 < b)
    {B : Fin r → Finset (Fin n)} (hne : ∀ i, (B i).Nonempty) (hnu : ∀ i, B i ≠ Finset.univ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hbd : ∀ i, (bd G (B i)).card ≤ b)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) :
    (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ T := by
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  set y : ℝ := 2 * (b / reE G) * T with hy
  have hy0 : 0 ≤ y := by positivity
  -- the sets with at most half of the edges on their boundary
  set S := Finset.univ.filter fun i => 2 * (bd G (B i)).card ≤ reE G with hS
  have hcard : r ≤ S.card + 3 := by
    have h1 : S.card + (Finset.univ.filter fun i => ¬ 2 * (bd G (B i)).card ≤ reE G).card = r :=
      (Finset.card_filter_add_card_filter_not _).trans (by simp)
    have h2 := card_filter_big_le hE hdis
    omega
  have h1 := card_le_of_parErrLe (ι := S) hq (by omega) hE (B := fun i => B i) (fun i => hne i) (fun i => hnu i)
    (fun i j hij => hdis i j fun h => hij (Subtype.ext h)) (Real.exp_pos (-y)) (fun i => by
      have h2 : 2 * ((bd G (B i)).card : ℝ) ≤ reE G := by exact_mod_cast (Finset.mem_filter.1 i.2).2
      have h3 : ((bd G (B i)).card : ℝ) ≤ b := by exact_mod_cast hbd i
      have h4 : ((bd G (B i)).card : ℝ) / reE G ≤ 1 / 2 := by
        rw [div_le_iff₀ hEr]
        linarith
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le (by positivity) h4) T)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 hEr.le) (Nat.cast_nonneg (α := ℝ) T)
      rw [hy]
      linarith) h
  rw [Fintype.card_coe] at h1
  -- `r ≤ 1337 e^{2y}`
  have h2 : (r : ℝ) ≤ 1337 * Real.exp (2 * y) := by
    have h3 : Real.exp (-y) ^ 2 * Real.exp (2 * y) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * y)).le
    rw [mul_assoc, h3, mul_one] at h4
    have h5 : (1 : ℝ) ≤ Real.exp (2 * y) := Real.one_le_exp (by positivity)
    have h6 : (r : ℝ) ≤ S.card + 3 := by exact_mod_cast hcard
    linarith
  have h3 : Real.log r ≤ 9 + 2 * y := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    have h4 : (1337 : ℝ) ≤ Real.exp 9 := by
      have h5 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      refine le_trans (by norm_num) (pow_le_pow_left₀ (show (0 : ℝ) ≤ 5 / 2 by norm_num) ?_ 9)
      linarith [Real.exp_one_gt_d9]
    rw [Real.log_le_iff_le_exp (by exact_mod_cast h0), Real.exp_add]
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  calc (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ (reE G : ℝ) / (4 * b) * (2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = T := by
        rw [hy]
        field_simp
        norm_num

/-! ## The lower bound from sites of low degree -/

/-- At most `deg v` edges leave the set `{v}`. -/
theorem card_bd_singleton_le (v : Fin n) :
    (bd G {v}).card ≤ (Finset.univ.filter fun u => G.Adj v u).card := by
  refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) fun p hp p' hp' h => ?_
  · obtain ⟨h1, -, h3⟩ := mem_bd.1 (Finset.mem_coe.1 hp)
    rw [Finset.mem_singleton.1 h1] at h3
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
  · have h1 := Finset.mem_singleton.1 (mem_bd.1 (Finset.mem_coe.1 hp)).1
    have h2 := Finset.mem_singleton.1 (mem_bd.1 (Finset.mem_coe.1 hp')).1
    exact Prod.ext (h1.trans h2.symm) h

/-- **Lower bound from sites of low degree.** If `T` gates have sector-`(2, 0)` error at most `ε ≤ 1/4` and every site
of `F` has degree at most `d`, then `T ≥ (E/(4d)) (log |F| − 9)`: `manyCuts_lower` for the one-site subsets of `F`. -/
theorem lowDegree_lower (hq : 2 ≤ q) (hn : 2 ≤ n) {T d : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 ε) (F : Finset (Fin n))
    (hd : ∀ v ∈ F, (Finset.univ.filter fun u => G.Adj v u).card ≤ d) :
    (reE G : ℝ) / (4 * d) * (Real.log F.card - 9) ≤ T := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · simp [hd0]
  rcases Nat.eq_zero_or_pos (reE G) with hE | hE
  · simp [hE]
  refine manyCuts_lower (B := fun i : Fin F.card => {((F.equivFin.symm i : F) : Fin n)}) hq hn hE hd0
    (fun i => Finset.singleton_nonempty _) (fun i h0 => ?_) (fun i j hij => ?_)
    (fun i => (card_bd_singleton_le _).trans (hd _ (F.equivFin.symm i).2)) (parErrLe_mono h hε)
  · have h1 := congrArg Finset.card h0
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  · rw [Finset.disjoint_singleton]
    exact fun h0 => hij (F.equivFin.symm.injective (Subtype.ext h0))

/-- Maximum degree at most `D`: `T ≥ (E/(4D)) (log n − 9)`. -/
theorem lowDegree_lower_maxDeg (hq : 2 ≤ q) (hn : 2 ≤ n) {T D : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 ε) (hD : MaxDegLe G D) :
    (reE G : ℝ) / (4 * D) * (Real.log n - 9) ≤ T := by
  have h1 := lowDegree_lower hq hn hε h Finset.univ fun v _ => hD v
  rwa [Finset.card_univ, Fintype.card_fin] at h1

/-! ## The lower bound from the classes -/

/-- At least half of the classes at cut level `κ` have at most `4κ` boundary edges. -/
theorem card_classes_le_two_mul (hn : 1 ≤ n) {κ : ℕ} (hκ : 1 ≤ κ) :
    (classes G κ).card ≤ 2 * ((classes G κ).filter fun S => (bd G S).card ≤ 4 * κ).card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := (sum_card_bd_classes_le G κ).trans (Nat.mul_le_mul_left 2 (card_crossEdges_le G κ))
  have h2 := Finset.card_filter_add_card_filter_not (s := classes G κ) fun S => (bd G S).card ≤ 4 * κ
  have h3 : ((classes G κ).filter fun S => ¬ (bd G S).card ≤ 4 * κ).card * (4 * κ) ≤
      ∑ S ∈ classes G κ, (bd G S).card := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset (fun S => ¬ (bd G S).card ≤ 4 * κ) (classes G κ)))
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ (fun S => (bd G S).card) _ fun S hS => ?_
    exact (not_le.1 (Finset.mem_filter.1 hS).2).le
  set m := ((classes G κ).filter fun S => ¬ (bd G S).card ≤ 4 * κ).card
  set c := (classes G κ).card
  have h4 : m * (4 * κ) ≤ 2 * (κ * c) := h3.trans (h1.trans (by gcongr; omega))
  have h5 : 2 * m ≤ c := by
    refine Nat.le_of_mul_le_mul_left (c := 2 * κ) ?_ (by omega)
    calc 2 * κ * (2 * m) = m * (4 * κ) := by ring
      _ ≤ 2 * (κ * c) := h4
      _ = 2 * κ * c := by ring
  omega

/-- **Lower bound from the classes.** If `T` gates have sector-`(2, 0)` error at most `1/4`, then
`(E/κ) log r_κ ≤ 16 T + 10 E/κ` for the number `r_κ` of classes at cut level `κ`. -/
theorem classes_log_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 0 < reE G) {κ T : ℕ} (hκ : 1 ≤ κ)
    (h : ParErrLe (iidLawW n q (reW G) T) 2 0 (1 / 4)) :
    (reE G : ℝ) / κ * Real.log (classes G κ).card ≤ 16 * T + 10 * ((reE G : ℝ) / κ) := by
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hκr : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hD : 0 ≤ (reE G : ℝ) / κ := by positivity
  rcases le_or_gt (classes G κ).card 1 with h1 | h1
  · have h2 : Real.log (classes G κ).card ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
    have h3 := mul_nonpos_of_nonneg_of_nonpos hD h2
    have h4 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  set F := (classes G κ).filter fun S => (bd G S).card ≤ 4 * κ with hF
  have hhalf : (classes G κ).card ≤ 2 * F.card := card_classes_le_two_mul (by omega) hκ
  have hmem : ∀ i : Fin F.card, ((F.equivFin.symm i : F) : Finset (Fin n)) ∈ classes G κ := fun i =>
    (Finset.mem_filter.1 (F.equivFin.symm i).2).1
  have hdisj : ∀ S ∈ classes G κ, ∀ S' ∈ classes G κ, S ≠ S' → Disjoint S S' := by
    intro S hS S' hS' hne
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    obtain ⟨y, rfl⟩ := mem_classes.1 hS'
    rw [Finset.disjoint_left]
    exact fun z hz hz' => hne ((cls_eq_of_mem hz).symm.trans (cls_eq_of_mem hz'))
  have hne : ∀ S ∈ classes G κ, S.Nonempty := by
    intro S hS
    obtain ⟨x, rfl⟩ := mem_classes.1 hS
    exact ⟨x, self_mem_cls κ x⟩
  have hnu : ∀ S ∈ classes G κ, S ≠ Finset.univ := by
    rintro S hS rfl
    obtain ⟨S', hS', hne'⟩ := Finset.exists_mem_ne h1 Finset.univ
    obtain ⟨x, hx⟩ := hne S' hS'
    exact Finset.disjoint_left.1 (hdisj _ hS' _ hS hne') hx (Finset.mem_univ x)
  have h2 := manyCuts_lower (r := F.card) (b := 4 * κ) hq hn hE (by omega)
    (B := fun i => ((F.equivFin.symm i : F) : Finset (Fin n))) (fun i => hne _ (hmem i)) (fun i => hnu _ (hmem i))
    (fun i j hij => hdisj _ (hmem i) _ (hmem j) fun h => hij (F.equivFin.symm.injective (Subtype.ext h)))
    (fun i => (Finset.mem_filter.1 (F.equivFin.symm i).2).2) h
  have hF0 : (0 : ℝ) < F.card := by exact_mod_cast (by omega : 0 < F.card)
  have h3 : Real.log (classes G κ).card ≤ 1 + Real.log F.card := by
    have h4 : ((classes G κ).card : ℝ) ≤ 2 * F.card := by exact_mod_cast hhalf
    refine (Real.log_le_log (by exact_mod_cast (by omega : 0 < (classes G κ).card)) h4).trans ?_
    rw [Real.log_mul (by norm_num) hF0.ne']
    linarith [Real.log_two_lt_d9]
  have h4 : (reE G : ℝ) / (4 * ((4 * κ : ℕ) : ℝ)) * (Real.log F.card - 9) =
      1 / 16 * ((reE G : ℝ) / κ * (Real.log F.card - 9)) := by
    push_cast
    field_simp
    ring
  rw [h4] at h2
  have h5 := mul_le_mul_of_nonneg_left h3 hD
  linarith

end StrongKDesign

end
