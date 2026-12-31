import Misc.Designs.Sharpenings.MatchingStrongAdditive.ThroughComponents
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.GlobalBurnIn
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.RegionComponents

/-!
# The squared norm of a typical operator after the burn-in

After `log n/(2 log (1/ρ)) + C` layers a typical positive semidefinite operator is truncated to the typical space, and then a
constant number of rounds follows: a constant number of layers, then a truncation. The result has a squared norm of at most a
constant times the one of the reduced operator on the reference.

One round. For a partition of the sites with a block of at least `(1 - η) n` sites, the twirls of the blocks give at most a
constant (`exists_sum_compNorm_le`; the permutations that are not through do not contribute, because the operator is typical).
For every other partition the potential `crossPot` is at least of order `η n`. A constant number of layers makes the
coefficient of the potential as small as needed. So the logarithm of the squared norm decreases by a constant times `n`. At
the start it is of order `n`.

## Main results

* `exists_hsN_partCE_giant_le`: partitions with a very large block; `exists_round`: one round;
* **`exists_hsN_roundsOut_le`**: the squared norm after all rounds;
* **`exists_traceNorm_roundsOut_le`**: the truncations change the operator by an exponentially small amount in trace norm.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-! ## Auxiliary facts -/

namespace RoundsAux

/-- A logarithm is below every linear function. -/
theorem exists_log_le (A C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * Real.log (n : ℝ) + C ≤ c * n := by
  have h1 := (Real.isLittleO_log_id_atTop.const_mul_left A).bound (half_pos hc)
  have hlim : ∀ᶠ x : ℝ in Filter.atTop, A * Real.log x + C ≤ c * x := by
    filter_upwards [h1, Filter.eventually_ge_atTop 0, Filter.eventually_ge_atTop (C / (c / 2))] with x hx hx0 hxC
    rw [id, Real.norm_of_nonneg hx0] at hx
    rw [div_le_iff₀ (half_pos hc)] at hxC
    have h2 := (Real.le_norm_self _).trans hx
    linarith only [h2, hxC]
  obtain ⟨y₀, h⟩ := Filter.eventually_atTop.1 hlim
  obtain ⟨N, hN⟩ := exists_nat_ge y₀
  exact ⟨N, fun n hn => h n (hN.trans (Nat.cast_le.2 hn))⟩

/-- An exponential is above every linear function. -/
theorem exists_le_exp (K : ℝ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) + K ≤ Real.exp (c * n) := by
  obtain ⟨N, hN⟩ := exists_log_le 1 (Real.log (1 + |K|)) hc
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hK : 0 < 1 + |K| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg K)
  have h1 := hN n ((le_max_left _ _).trans hn)
  have h2 : (1 + |K|) * n ≤ Real.exp (c * n) := by
    rw [← Real.log_le_iff_le_exp (mul_pos hK hn0), Real.log_mul hK.ne' hn0.ne']
    linarith only [h1]
  have h3 : |K| ≤ |K| * n := le_mul_of_one_le_right (abs_nonneg K) hn1
  linarith only [h2, h3, le_abs_self K]

/-! ### The trace norm -/

section TraceNorm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem traceNorm_add_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ApproxDesign.traceNorm (A + B) ≤ ApproxDesign.traceNorm A + ApproxDesign.traceNorm B := by
  obtain ⟨S, hS, hS1, h⟩ := ApproxDesign.exists_sign_eq_traceNorm (hA.add hB)
  have h1 := re_trace_sign_mul_le hA hS hS1
  have h2 := re_trace_sign_mul_le hB hS hS1
  rw [← h, Matrix.mul_add, trace_add, Complex.add_re]
  exact add_le_add h1 h2

theorem traceNorm_le_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ApproxDesign.traceNorm A ≤ A.trace.re := by
  have h1 : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [ApproxDesign.traceNorm_eq_sum_abs_eigenvalues hA.isHermitian, h1]
  exact Finset.sum_le_sum fun i _ => (abs_of_nonneg (hA.eigenvalues_nonneg i)).le

/-- A linear map that is positive and keeps the trace does not increase the trace norm. -/
theorem traceNorm_map_le (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (h1 : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    (h2 : ∀ X, (Φ X).trace.re = X.trace.re) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ApproxDesign.traceNorm (Φ A) ≤ ApproxDesign.traceNorm A := by
  obtain ⟨P, N, hP, hN, hPN, h⟩ := exists_jordan hA
  have h3 := traceNorm_le_trace (h1 P hP)
  have h4 := traceNorm_le_trace (h1 N hN)
  rw [h2] at h3 h4
  have h5 := traceNorm_sub_le (h1 P hP).isHermitian (h1 N hN).isHermitian
  have h6 : Φ A = Φ P - Φ N := by rw [hPN, map_sub]
  rw [h6]
  linarith only [h, h3, h4, h5]

end TraceNorm

/-- The squared norm of a positive semidefinite matrix is at most the dimension of the first factor times the one of its
partial trace. -/
theorem hsN_le_card_mul_traceOut {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) : hsN Y ≤ (Fintype.card ι : ℝ) * hsN (traceOut Y) := by
  obtain ⟨O, hO⟩ : ∃ O : ι × ι → Matrix ι ι ℂ, ∀ a b x y, O (a, b) x y = if x = a ∧ y = b then (1 : ℂ) else 0 :=
    ⟨fun p => Matrix.of fun x y => if x = p.1 ∧ y = p.2 then (1 : ℂ) else 0, fun _ _ _ _ => rfl⟩
  have hO1 : ∀ a b, O (a, b) a b = 1 := fun a b => by
    rw [hO]
    exact ite_eq_left ⟨rfl, rfl⟩
  have hO2 : ∀ a b x z, z ≠ b → O (a, b) x z = 0 := fun a b x z hz => by
    rw [hO]
    exact ite_eq_right fun h => hz h.2
  have hO3 : ∀ a b x z, x ≠ a → O (a, b) x z = 0 := fun a b x z hx => by
    rw [hO]
    exact ite_eq_right fun h => hx h.1
  have hl : ∀ a b x y, (O (a, b) * (O (a, b))ᴴ) x y = if x = a ∧ y = a then (1 : ℂ) else 0 := by
    intro a b x y
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.conjTranspose_apply]
      by_cases h1 : x = a
      · by_cases h2 : y = a
        · rw [h1, h2, hO1, star_one, mul_one]
          exact (ite_eq_left ⟨rfl, rfl⟩).symm
        · rw [hO3 a b y b h2, star_zero, mul_zero]
          exact (ite_eq_right fun h => h2 h.2).symm
      · rw [hO3 a b x b h1, zero_mul]
        exact (ite_eq_right fun h => h1 h.1).symm
    · intro z _ hz
      rw [hO2 a b x z hz, zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h
  have hr : ∀ a b x y, ((O (a, b))ᴴ * O (a, b)) x y = if x = b ∧ y = b then (1 : ℂ) else 0 := by
    intro a b x y
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.conjTranspose_apply]
      by_cases h1 : x = b
      · by_cases h2 : y = b
        · rw [h1, h2, hO1, star_one, mul_one]
          exact (ite_eq_left ⟨rfl, rfl⟩).symm
        · rw [hO2 a b a y h2, mul_zero]
          exact (ite_eq_right fun h => h2 h.2).symm
      · rw [hO2 a b a x h1, star_zero, zero_mul]
        exact (ite_eq_right fun h => h1 h.1).symm
    · intro z _ hz
      rw [hO3 a b z y hz, mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  have hsum : ∀ x y : ι, ∑ a : ι, (if x = a ∧ y = a then (1 : ℂ) else 0) = (1 : Matrix ι ι ℂ) x y := by
    intro x y
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x
      · rw [h, Matrix.one_apply_eq]
        exact ite_eq_left ⟨rfl, rfl⟩
      · rw [Matrix.one_apply_ne (Ne.symm h)]
        exact ite_eq_right fun h' => h h'.2
    · intro a _ ha
      exact ite_eq_right fun h => ha h.1.symm
    · exact fun h => absurd (Finset.mem_univ x) h
  have e1 : (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ) - ∑ p, O p * (O p)ᴴ = 0 := by
    ext x y
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.zero_apply,
      Finset.sum_comm]
    simp only [hl, hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.real_smul, Complex.ofReal_natCast, sub_self]
  have e2 : (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℂ) - ∑ p, (O p)ᴴ * O p = 0 := by
    ext x y
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.zero_apply]
    simp only [hr, hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.real_smul, Complex.ofReal_natCast, sub_self]
  have h := sum_hsN_traceOut_mul_le O (c := (Fintype.card ι : ℝ))
    (by
      rw [e1]
      exact Matrix.PosSemidef.zero)
    (by
      rw [e2]
      exact Matrix.PosSemidef.zero) hY
  have e3 : ∀ a b (u v : κ), traceOut ((O (a, b) ⊗ₖ (1 : Matrix κ κ ℂ)) * Y) u v = Y (b, u) (a, v) := by
    intro a b u v
    rw [Ops.traceOut_kron_mul_apply, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [hO1, one_mul]
      · intro z _ hz
        rw [hO2 a b a z hz, zero_mul]
      · exact fun h => absurd (Finset.mem_univ b) h
    · intro z _ hz
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hO3 a b z w hz, zero_mul]
    · exact fun h => absurd (Finset.mem_univ a) h
  have e4 : hsN Y = ∑ a : ι, ∑ v : κ, ∑ b : ι, ∑ u : κ, ‖Y (b, u) (a, v)‖ ^ 2 := by
    rw [hsN_eq_sum]
    simp only [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) h
  rw [e4, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hsN_eq_sum, e3]
  exact Finset.sum_comm

/-! ### Components -/

theorem compNorm_nonneg {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t))
    (B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : 0 ≤ compNorm π B X :=
  hsNorm_nonneg _

theorem refNorm_nonneg {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : 0 ≤ refNorm X := hsNorm_nonneg _

theorem compNorm_sub_le {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t))
    (B : Finset (Fin n)) (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    compNorm π B (X - Y) ≤ compNorm π B X + compNorm π B Y := by
  have h1 : hsNorm (-(siteComp B (permR n q α π * Y))) = hsNorm (siteComp B (permR n q α π * Y)) := by
    unfold hsNorm
    rw [hsN_neg]
  have h2 : siteComp B (permR n q α π * (X - Y)) =
      siteComp B (permR n q α π * X) + -(siteComp B (permR n q α π * Y)) := by
    rw [Matrix.mul_sub, map_sub, sub_eq_add_neg]
  unfold compNorm
  rw [h2, ← h1]
  exact hsNorm_add_le _ _

/-- The squares of a sum with a constant error. -/
theorem sum_sq_le {β : Type*} (s : Finset β) {f g : β → ℝ} {v : ℝ} (hf : ∀ b ∈ s, 0 ≤ f b)
    (h : ∀ b ∈ s, f b ≤ g b + v) : ∑ b ∈ s, f b ^ 2 ≤ 2 * ∑ b ∈ s, g b ^ 2 + s.card * (2 * v ^ 2) := by
  have h1 : ∀ b ∈ s, f b ^ 2 ≤ 2 * g b ^ 2 + 2 * v ^ 2 := by
    intro b hb
    have h2 := pow_le_pow_left₀ (hf b hb) (h b hb) 2
    have h3 := sq_nonneg (g b - v)
    linarith only [h2, h3]
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h4
  exact h4

/-- The error of the truncations, summed over the `2^w` subsets of a small set. -/
theorem pow_card_mul_sq_le {q t w : ℕ} (hq : 1 ≤ q) {c x G N : ℝ}
    (hw : (w : ℝ) * Real.log (2 * (q : ℝ) ^ (2 * t)) ≤ c / 2 * x) (hG : 4 * G ^ 2 ≤ Real.exp (c / 2 * x)) :
    (2 : ℝ) ^ w * (G * (2 * (q : ℝ) ^ (t * w) * √(Real.exp (-c * x)) * N)) ^ 2 ≤ N ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : 0 < 2 * (q : ℝ) ^ (2 * t) := mul_pos two_pos (pow_pos hq0 _)
  have h1 : (2 : ℝ) ^ w * ((q : ℝ) ^ (t * w)) ^ 2 ≤ Real.exp (c / 2 * x) := by
    have e : (2 : ℝ) ^ w * ((q : ℝ) ^ (t * w)) ^ 2 = (2 * (q : ℝ) ^ (2 * t)) ^ w := by
      have e1 : (2 * (q : ℝ) ^ (2 * t)) ^ w = (2 : ℝ) ^ w * ((q : ℝ) ^ (2 * t)) ^ w := mul_pow _ _ _
      have e2 : ((q : ℝ) ^ (2 * t)) ^ w = (q : ℝ) ^ (2 * t * w) := (pow_mul _ _ _).symm
      have e3 : ((q : ℝ) ^ (t * w)) ^ 2 = (q : ℝ) ^ (t * w * 2) := (pow_mul _ _ _).symm
      rw [e1, e2, e3, show t * w * 2 = 2 * t * w by ring]
    have e' : (2 * (q : ℝ) ^ (2 * t)) ^ w = Real.exp ((w : ℝ) * Real.log (2 * (q : ℝ) ^ (2 * t))) := by
      rw [Real.exp_nat_mul, Real.exp_log hb]
    rw [e, e']
    exact Real.exp_le_exp.2 hw
  have h2 : √(Real.exp (-c * x)) ^ 2 = Real.exp (-c * x) := Real.sq_sqrt (Real.exp_pos _).le
  have h3 : Real.exp (c / 2 * x) * Real.exp (c / 2 * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show c / 2 * x + c / 2 * x + -c * x = 0 by ring, Real.exp_zero]
  have h4 : (2 : ℝ) ^ w * ((q : ℝ) ^ (t * w)) ^ 2 * (4 * G ^ 2) ≤ Real.exp (c / 2 * x) * Real.exp (c / 2 * x) :=
    mul_le_mul h1 hG (by positivity) (Real.exp_pos _).le
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-c * x)).le) (sq_nonneg N)
  rw [h3, one_mul] at h5
  have h6 : (2 : ℝ) ^ w * (G * (2 * (q : ℝ) ^ (t * w) * √(Real.exp (-c * x)) * N)) ^ 2 =
      (2 : ℝ) ^ w * ((q : ℝ) ^ (t * w)) ^ 2 * (4 * G ^ 2) * √(Real.exp (-c * x)) ^ 2 * N ^ 2 := by ring
  rw [h6, h2]
  exact h5

/-! ### The averaged channel -/

section Channel

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem re_trace_matchOut (T : ℕ) (X : SecOp n q p p' α) : (matchOut p p' α n T X).trace.re = X.trace.re := by
  have h1 := (isCondExp_haarCE p p' α).trace (matchOut p p' α n T X)
  have h2 := (isCondExp_haarCE p p' α).trace X
  rw [haarCE_matchOut, h2] at h1
  rw [← h1]

theorem isHermitian_matchOut (T : ℕ) {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    (matchOut p p' α n T X).IsHermitian := by
  obtain ⟨P, N, hP, hN, hPN, -⟩ := exists_jordan hX
  rw [hPN, map_sub]
  exact (posSemidef_matchOut p p' α T hP).isHermitian.sub (posSemidef_matchOut p p' α T hN).isHermitian

/-- The averaged channel does not increase the trace norm. -/
theorem traceNorm_matchOut_le (T : ℕ) {X : SecOp n q p p' α} (hX : X.IsHermitian) :
    ApproxDesign.traceNorm (matchOut p p' α n T X) ≤ ApproxDesign.traceNorm X :=
  traceNorm_map_le (matchOut p p' α n T) (fun _ hY => posSemidef_matchOut p p' α T hY)
    (fun Y => re_trace_matchOut T Y) hX

theorem hsN_traceOut_matchOut (hq : 1 ≤ q) (T : ℕ) (Y : SecOp n q p p' α) :
    hsN (traceOut (matchOut p p' α n T Y)) = hsN (traceOut Y) := by
  rw [hsN_traceOut_eq_refNorm hq, refNorm_pT_matchOut hq, ← hsN_traceOut_eq_refNorm hq]

/-- An operator on the reference is fixed by the global twirl. -/
theorem haarCE_ref (g : Matrix α α ℂ) :
    haarCE p p' α ((1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g) =
      (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ g := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  rw [coe_parRepA, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

end Channel

/-! ### Partitions -/

section Partitions

variable {n q : ℕ} (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-- The twirls of all blocks give at most the squared norm after the twirl of one block. -/
theorem hsN_partCE_le_regionCE {Qs : List (Finset (Fin n))} (hQs : ValidP Qs) {A : Finset (Fin n)} (hA : A ∈ Qs)
    (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : hsN (partCE t α Qs Z) ≤ hsN (regionCE t 0 α A Z) := by
  have hp : Qs.Perm (A :: Qs.erase A) := List.perm_cons_erase hA
  rw [partCE_perm t α hQs.1 hp, siteTw_partCE_cons]
  exact hsN_map_le (isCondExp_partCE t α (List.pairwise_cons.1 (hQs.perm hp).1).2) _

/-- For even `n` the output of a random perfect matching is fixed by the twirls of the single sites. -/
theorem partCE_singlesP_matchOut_succ (hn : Even n) (T : ℕ) (Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    partCE t α (singlesP n) (matchOut t 0 α n (T + 1) Z) = matchOut t 0 α n (T + 1) Z := by
  rw [matchOut_succ]
  unfold StrongKDesign.layerAvg
  rw [map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  exact partCE_chanList_singlesP t α (exists_mem_matchLayer hn σ) _

end Partitions

end RoundsAux

open RoundsAux

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- `j` rounds of `m` layers and a truncation, after a first truncation. -/
def roundsOut (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (m : ℕ) :
    ℕ → SecOp n q (r + 1) (r' + 1) α → SecOp n q (r + 1) (r' + 1) α
  | 0, W => truncOut P W
  | j + 1, W => truncOut P (matchOut (r + 1) (r' + 1) α n m (roundsOut P m j W))

theorem posSemidef_roundsOut {x : ℝ} {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ}
    (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (roundsOut P m j W).PosSemidef := by
  induction j with
  | zero => exact posSemidef_truncOut hP hW
  | succ j ih => exact posSemidef_truncOut hP (posSemidef_matchOut (r + 1) (r' + 1) α m ih)

theorem typ_roundsOut {x : ℝ} {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ}
    (hP : IsTrunc x P) (m j : ℕ) (W : SecOp n q (r + 1) (r' + 1) α) : Typ x (roundsOut P m j W) := by
  cases j with
  | zero => exact typ_truncOut hP W
  | succ j => exact typ_truncOut hP _

theorem truncOut_ref_mul (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (g : Matrix α α ℂ)
    (W : SecOp n q (r + 1) (r' + 1) α) :
    truncOut P (((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * W *
        ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g)) =
      ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * truncOut P W *
        ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) := by
  have key : ∀ A G : SecOp n q (r + 1) (r' + 1) α, A * G = G * A → A * (G * W * G) * A = G * (A * W * A) * G := by
    intro A G h
    calc A * (G * W * G) * A = A * G * W * (G * A) := by simp only [Matrix.mul_assoc]
      _ = G * A * W * (A * G) := by rw [h]
      _ = G * (A * W * A) * G := by simp only [Matrix.mul_assoc]
  unfold truncOut
  refine key _ _ ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- An operator on the reference commutes with the rounds. -/
theorem roundsOut_ref_mul (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (m j : ℕ)
    (g : Matrix α α ℂ) (W : SecOp n q (r + 1) (r' + 1) α) :
    roundsOut P m j (((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * W *
        ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g)) =
      ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * roundsOut P m j W *
        ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) := by
  induction j with
  | zero => exact truncOut_ref_mul P g W
  | succ j ih =>
    have e : ∀ X : SecOp n q (r + 1) (r' + 1) α,
        roundsOut P m (j + 1) X = truncOut P (matchOut (r + 1) (r' + 1) α n m (roundsOut P m j X)) := fun _ => rfl
    rw [e, e, ih, matchOut_mul_mul_of_haarCE_fixed (r + 1) (r' + 1) α m (haarCE_ref g) (haarCE_ref g), truncOut_ref_mul]

/-! ## The operators before the truncations -/

/-- The operator before the last truncation of `roundsOut P m j W`. -/
def roundIn (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (m : ℕ) :
    ℕ → SecOp n q (r + 1) (r' + 1) α → SecOp n q (r + 1) (r' + 1) α
  | 0, W => W
  | j + 1, W => matchOut (r + 1) (r' + 1) α n m (roundsOut P m j W)

theorem roundsOut_eq_truncOut (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (m j : ℕ)
    (W : SecOp n q (r + 1) (r' + 1) α) : roundsOut P m j W = truncOut P (roundIn P m j W) := by
  cases j with
  | zero => rfl
  | succ j => rfl

section RoundIn

variable {x : ℝ} {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ}

theorem posSemidef_roundIn (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (roundIn P m j W).PosSemidef := by
  cases j with
  | zero => exact hW
  | succ j => exact posSemidef_matchOut (r + 1) (r' + 1) α m (posSemidef_roundsOut hP m j hW)

theorem re_trace_roundIn_le (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (roundIn P m j W).trace.re ≤ W.trace.re := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    show (matchOut (r + 1) (r' + 1) α n m (roundsOut P m j W)).trace.re ≤ _
    rw [re_trace_matchOut, roundsOut_eq_truncOut]
    exact (re_trace_truncOut_le hP (posSemidef_roundIn hP m j hW)).trans ih

theorem re_trace_roundsOut_le (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef) :
    (roundsOut P m j W).trace.re ≤ W.trace.re := by
  rw [roundsOut_eq_truncOut]
  exact (re_trace_truncOut_le hP (posSemidef_roundIn hP m j hW)).trans (re_trace_roundIn_le hP m j hW)

theorem refNorm_pT_roundIn_le (hq : 1 ≤ q) (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α}
    (hW : W.PosSemidef) : refNorm (pT (roundIn P m j W)) ≤ refNorm (pT W) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    show refNorm (pT (matchOut (r + 1) (r' + 1) α n m (roundsOut P m j W))) ≤ _
    rw [refNorm_pT_matchOut hq, roundsOut_eq_truncOut]
    exact (refNorm_pT_truncOut_le hq hP (posSemidef_roundIn hP m j hW)).trans ih

theorem refNorm_pT_roundsOut_le (hq : 1 ≤ q) (hP : IsTrunc x P) (m j : ℕ) {W : SecOp n q (r + 1) (r' + 1) α}
    (hW : W.PosSemidef) : refNorm (pT (roundsOut P m j W)) ≤ refNorm (pT W) := by
  rw [roundsOut_eq_truncOut]
  exact (refNorm_pT_truncOut_le hq hP (posSemidef_roundIn hP m j hW)).trans (refNorm_pT_roundIn_le hq hP m j hW)

/-- **The weight of `P` before every truncation**, from the bound for one circuit of at most `M` layers. -/
theorem roundIn_weight (hq : 1 ≤ q) (hP : IsTrunc x P) {ε M : ℝ} (hε : 0 ≤ ε)
    (H : ∀ (T : ℕ) (Y : SecOp n q (r + 1) (r' + 1) α), (T : ℝ) ≤ M → Y.PosSemidef → Typ x Y →
      ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y).trace.re ≤ ε * Y.trace.re ∧
        hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n T Y)) ≤ ε ^ 2 * hsN (traceOut Y))
    {a m : ℕ} (ha : (a : ℝ) ≤ M) (hm : (m : ℝ) ≤ M) {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef)
    (hT : Typ x Y) (i : ℕ) :
    ((P ⊗ₖ (1 : Matrix α α ℂ)) * roundIn P m i (matchOut (r + 1) (r' + 1) α n a Y)).trace.re ≤ ε * Y.trace.re ∧
      hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * roundIn P m i (matchOut (r + 1) (r' + 1) α n a Y))) ≤
        ε ^ 2 * hsN (traceOut (roundIn P m i (matchOut (r + 1) (r' + 1) α n a Y))) := by
  have hW := posSemidef_matchOut (r + 1) (r' + 1) α a hY
  cases i with
  | zero =>
    show ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n a Y).trace.re ≤ ε * Y.trace.re ∧
      hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n a Y)) ≤
        ε ^ 2 * hsN (traceOut (matchOut (r + 1) (r' + 1) α n a Y))
    rw [hsN_traceOut_matchOut hq a Y]
    exact H a Y ha hY hT
  | succ i =>
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = roundsOut P m i (matchOut (r + 1) (r' + 1) α n a Y) := ⟨_, rfl⟩
    have h1 : Z.PosSemidef := by
      rw [hZ]
      exact posSemidef_roundsOut hP m i hW
    have h2 : Typ x Z := by
      rw [hZ]
      exact typ_roundsOut hP m i _
    have h3 : Z.trace.re ≤ Y.trace.re := by
      have h := re_trace_roundsOut_le hP m i hW
      rw [re_trace_matchOut, ← hZ] at h
      exact h
    have e : roundIn P m (i + 1) (matchOut (r + 1) (r' + 1) α n a Y) = matchOut (r + 1) (r' + 1) α n m Z := by
      rw [hZ]
      rfl
    rw [e, hsN_traceOut_matchOut hq m Z]
    obtain ⟨h4, h5⟩ := H m Z hm h1 h2
    exact ⟨h4.trans (mul_le_mul_of_nonneg_left h3 hε), h5⟩

/-- **The components after `j` rounds.** They differ from the ones without truncations by the propagated errors. -/
theorem compNorm_matchOut_roundsOut_le (hq : 1 ≤ q) (hP : IsTrunc x P) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ)
    {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef)
    (h : ∀ i : ℕ, hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * roundIn P m i W)) ≤
      ε ^ 2 * hsN (traceOut (roundIn P m i W)))
    {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} (hπ : IsThrough (r + 1) (r' + 1) π) (B : Finset (Fin n)) (j : ℕ) :
    ∀ s : ℕ, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n s (roundsOut P m j W))) ≤
      compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (j * m + s) W)) +
        ((j : ℝ) + 1) * (2 * (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) * √ε * refNorm (pT W)) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 2 * (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) * √ε * refNorm (pT W) := ⟨_, rfl⟩
  rw [← he]
  have hstep : ∀ i s : ℕ, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n s (roundsOut P m i W))) ≤
      compNorm π B (pT (matchOut (r + 1) (r' + 1) α n s (roundIn P m i W))) + e := by
    intro i s
    obtain ⟨V, hV⟩ : ∃ V, V = roundIn P m i W := ⟨_, rfl⟩
    have hVpos : V.PosSemidef := by
      rw [hV]
      exact posSemidef_roundIn hP m i hW
    have hVref : refNorm (pT V) ≤ refNorm (pT W) := by
      rw [hV]
      exact refNorm_pT_roundIn_le hq hP m i hW
    have hVh := h i
    rw [← hV] at hVh
    have e1 : pT (matchOut (r + 1) (r' + 1) α n s (truncOut P V)) = pT (matchOut (r + 1) (r' + 1) α n s V) -
        pT (matchOut (r + 1) (r' + 1) α n s (V - truncOut P V)) := by
      have e2 : ∀ A E : SecOp n q (r + 1) (r' + 1) α, pT (matchOut (r + 1) (r' + 1) α n s (A - E)) =
          pT (matchOut (r + 1) (r' + 1) α n s A) - pT (matchOut (r + 1) (r' + 1) α n s E) := fun A E => by
        rw [map_sub, map_sub]
      rw [← e2, sub_sub_cancel]
    rw [roundsOut_eq_truncOut, ← hV, e1]
    refine (compNorm_sub_le _ _ _ _).trans (add_le_add le_rfl ?_)
    refine (compNorm_through_truncErr_le hq hε hP hVpos hVh hπ s B).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left hVref (by positivity)
  induction j with
  | zero =>
    intro s
    have h1 := hstep 0 s
    have e1 : 0 * m + s = s := by rw [Nat.zero_mul, Nat.zero_add]
    have e2 : ((0 : ℕ) : ℝ) + 1 = 1 := by rw [Nat.cast_zero, zero_add]
    rw [e1, e2, one_mul]
    exact h1
  | succ j ih =>
    intro s
    have h1 := hstep (j + 1) s
    have e1 : matchOut (r + 1) (r' + 1) α n s (roundIn P m (j + 1) W) =
        matchOut (r + 1) (r' + 1) α n (m + s) (roundsOut P m j W) :=
          (matchOut_add (r + 1) (r' + 1) α m s (roundsOut P m j W)).symm
    have e2 : (j + 1) * m + s = j * m + (m + s) := by ring
    have h2 := ih (m + s)
    rw [e1] at h1
    rw [e2, Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2]

end RoundIn

/-! ## Constants of the rounds -/

/-- The start: the squared norm is at most exponentially large. -/
theorem hsN_le_index (hq : 1 ≤ q) {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) :
    hsN Y ≤ (q : ℝ) ^ (4 * (r + 1 + (r' + 1)) * n) * refNorm (pT Y) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := hsN_le_card_mul_traceOut hY
  have hc : (Fintype.card (PReg n q (r + 1) (r' + 1)) : ℝ) = (q : ℝ) ^ ((r + 1 + (r' + 1)) * n) := by
    have h : Fintype.card (PReg n q (r + 1) (r' + 1)) = q ^ ((r + 1 + (r' + 1)) * n) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul, ← pow_add, show n * (r + 1) + n * (r' + 1) = (r + 1 + (r' + 1)) * n by ring]
    rw [h, Nat.cast_pow]
  rw [hsN_traceOut_eq_refNorm hq, hc, ← mul_assoc, ← pow_add] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 ?_) (sq_nonneg _))
  rw [Nat.mul_assoc]
  generalize (r + 1 + (r' + 1)) * n = k
  omega

/-- A partition without a very large block has a large potential. -/
theorem crossPot_ge_of_no_giant {η : ℝ} {P : List (Finset (Fin n))} (hP : ValidP P)
    (h : ∀ A ∈ P, η * n < ((Aᶜ).card : ℝ)) : η * n / 400 ≤ crossPot P := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · have h1 := crossPot_nonneg P
    have h2 : (n : ℝ) = 0 := by rw [h0, Nat.cast_zero]
    rw [h2, mul_zero, zero_div]
    exact h1
  · obtain ⟨B, hB, hmax⟩ := hP.exists_largest hn
    have h1 := card_compl_le_sepRho hP hn hmax
    have h2 := h B hB
    have h3 := potPhi_nonneg P
    unfold crossPot
    linarith only [h1, h2, h3]

theorem crossPot_le_three_mul (hn : 1 ≤ n) {P : List (Finset (Fin n))} (hP : ValidP P) : crossPot P ≤ 3 * n := by
  have h1 := crossPot_le hP hn
  have h2 := sepRho_le P
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h1, h2, h3]

/-- `crossPot` is at most linear in the number of sites. -/
theorem exists_crossPot_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : List (Finset (Fin n))), 1 ≤ n → ValidP P →
    0 ≤ crossPot P ∧ crossPot P ≤ C * n :=
  ⟨3, by norm_num, fun _ P hn hP => ⟨crossPot_nonneg P, crossPot_le_three_mul hn hP⟩⟩

/-! ## Partitions with a very large block -/

/-- **Partitions with a very large block**, for the operator after `j` rounds of `m` layers. -/
theorem exists_hsN_partCE_giant_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {ρ : ℝ} (hρ : 2 / ((q : ℝ) ^ 2 + 1) < ρ) (hρ1 : ρ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ η C D : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ J m : ℕ, ∃ n₀ : ℕ,
      ∀ (n a j : ℕ) (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (α : Type) [Fintype α]
        [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n → IsTrunc (δ * n) P → Y.PosSemidef →
        Typ (δ * n) Y → Real.log n / (2 * Real.log (1 / ρ)) + C ≤ a → a ≤ n → j ≤ J →
          ∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n →
            hsN (partCE (r + 1 + (r' + 1)) α Qs (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y)))) ≤
              D * refNorm (pT Y) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨δa, hδa, ha⟩ := exists_trunc_small hq r r'
  obtain ⟨δb, hδb, hb⟩ := exists_sum_compNorm_le hq r r' hρ hρ1
  obtain ⟨m₀, hm₀⟩ := exists_hsN_regionCE_le hq (r + 1 + (r' + 1))
  refine ⟨min δa δb, lt_min hδa hδb, fun δ hδ hδ0 => ?_⟩
  obtain ⟨c₁, n₁, hc₁, h₁⟩ := ha δ hδ (hδ0.trans (min_le_left _ _))
  obtain ⟨n₂, η₂, c₂, C, D₂, hη₂, hc₂, hD₂, h₂⟩ := hb δ hδ (hδ0.trans (min_le_right _ _))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * (q : ℝ) ^ (2 * (r + 1 + (r' + 1)))) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    refine Real.log_pos ?_
    have h := one_le_pow₀ (n := 2 * (r + 1 + (r' + 1))) hqR
    linarith only [h]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min η₂ δ) (min (1 / 2) (c₁ / (2 * L))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (lt_min hη₂ hδ) (lt_min (by norm_num) (div_pos hc₁ (mul_pos two_pos hL0)))
  have hηa : η ≤ η₂ := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ δ := by
    rw [hη]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ 1 / 2 := by
    rw [hη]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η * L ≤ c₁ / 2 := by
    have h : η ≤ c₁ / (2 * L) := by
      rw [hη]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos two_pos hL0)] at h
    linarith only [h]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 2 * ((Fintype.card (Equiv.Perm (Fin (r + 1 + (r' + 1)))) : ℝ) * (2 * D₂ + 2)) :=
    ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hF]
    exact mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hD₂]))
  refine ⟨η, C, F, hη0, hηc, hF0, fun J m => ?_⟩
  obtain ⟨n₃, h₃⟩ := exists_le_exp ((J : ℝ) * m) hc₂
  obtain ⟨n₄, h₄⟩ := exists_le_exp (m : ℝ) hc₁
  obtain ⟨n₅, h₅⟩ := exists_le_exp (4 * ((J : ℝ) + 1) ^ 2) (half_pos hc₁)
  refine ⟨max (max n₁ n₂) (max (max n₃ n₄) (max n₅ (2 * m₀))), ?_⟩
  intro n a j P α _ _ Y hn he hP hY hT ha₁ ha₂ hj Qs hQs A hA hAc
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn4 : n₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn5 : n₅ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn6 : 2 * m₀ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have haR : (a : ℝ) ≤ n := by exact_mod_cast ha₂
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hN0 : 0 ≤ refNorm (pT Y) := refNorm_nonneg _
  have hW : (matchOut (r + 1) (r' + 1) α n a Y).PosSemidef := posSemidef_matchOut (r + 1) (r' + 1) α a hY
  -- the weight of `P` before every truncation
  have haM : (a : ℝ) ≤ Real.exp (c₁ * n) := by
    have h := h₄ n hn4
    have h' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith only [h, h', haR]
  have hmM : (m : ℝ) ≤ Real.exp (c₁ * n) := by
    have h := h₄ n hn4
    linarith only [h, hnR]
  have hwt := fun i : ℕ => (roundIn_weight hq1 hP (Real.exp_pos (-c₁ * n)).le
    (fun T Y' hT' hY' hTyp => h₁ n T P α Y' hn1 he hT' hP hY' hTyp) haM hmM hY hT i).2
  -- the block `A` is large
  have hAm : m₀ ≤ A.card := by
    have h1 := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at h1
    have h2 : (A.card : ℝ) + ((Aᶜ).card : ℝ) = n := by exact_mod_cast h1
    have h3 : 2 * (m₀ : ℝ) ≤ n := by exact_mod_cast hn6
    have h4 := mul_le_mul_of_nonneg_right hηc hnR
    have h5 : (m₀ : ℝ) ≤ A.card := by linarith only [h2, h3, h4, hAc]
    exact_mod_cast h5
  refine (hsN_partCE_le_regionCE (r + 1 + (r' + 1)) α hQs hA _).trans ((hm₀ n α A hAm _).trans ?_)
  have hπ : ∀ π : Equiv.Perm (Fin (r + 1 + (r' + 1))), ∑ B ∈ Aᶜ.powerset,
      compNorm π B (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) ^ 2 ≤
        (2 * D₂ + 2) * refNorm (pT Y) ^ 2 := by
    intro π
    by_cases ht : IsThrough (r + 1) (r' + 1) π
    · obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((J : ℝ) + 1) * (2 * (q : ℝ) ^ ((r + 1 + (r' + 1)) * (Aᶜ).card) *
        √(Real.exp (-c₁ * n)) * refNorm (pT Y)) := ⟨_, rfl⟩
      have h5 : ∀ B ∈ Aᶜ.powerset, compNorm π B (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) ≤
          compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (a + j * m) Y)) + v := by
        intro B hB
        have h6 := compNorm_matchOut_roundsOut_le hq1 hP (Real.exp_pos (-c₁ * n)).le m hW hwt ht B j 0
        rw [matchOut_zero, Nat.add_zero (j * m), refNorm_pT_matchOut hq1, ← matchOut_add] at h6
        refine h6.trans (add_le_add le_rfl ?_)
        rw [hv]
        have h7 : (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) ≤ (q : ℝ) ^ ((r + 1 + (r' + 1)) * (Aᶜ).card) :=
          pow_le_pow_right₀ hqR (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.mem_powerset.1 hB)))
        have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg (Real.exp (-c₁ * n)))) hN0
        exact mul_le_mul (by linarith only [hjR]) h8 (mul_nonneg (by positivity) hN0) (by positivity)
      have h50 : ∀ B ∈ Aᶜ.powerset,
          0 ≤ compNorm π B (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) := fun B _ => compNorm_nonneg π B _
      have h7 := sum_sq_le Aᶜ.powerset h50 h5
      have h8 : ∑ B ∈ Aᶜ.powerset, compNorm π B (pT (matchOut (r + 1) (r' + 1) α n (a + j * m) Y)) ^ 2 ≤
          D₂ * refNorm (pT Y) ^ 2 := by
        refine h₂ n (a + j * m) α Y hn2 he hY hT ?_ ?_ π ht Aᶜ (hAc.trans (mul_le_mul_of_nonneg_right hηa hnR))
        · exact ha₁.trans (by exact_mod_cast Nat.le_add_right a (j * m))
        · have h := h₃ n hn3
          have h' := mul_le_mul_of_nonneg_right hjR (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
          rw [Nat.cast_add, Nat.cast_mul]
          linarith only [h, h', haR]
      have h9 : (2 : ℝ) ^ (Aᶜ).card * v ^ 2 ≤ refNorm (pT Y) ^ 2 := by
        rw [hv]
        refine pow_card_mul_sq_le hq1 ?_ ?_
        · rw [← hL]
          have h := mul_le_mul_of_nonneg_right hAc hL0.le
          have h' := mul_le_mul_of_nonneg_right hηd hnR
          linarith only [h, h']
        · have h := h₅ n hn5
          linarith only [h, hnR]
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h7
      linarith only [h7, h8, h9]
    · have h0 : ∑ B ∈ Aᶜ.powerset,
          compNorm π B (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have h1 : (B.card : ℝ) ≤ (Aᶜ).card := by
          exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hB)
        have h2 : (B.card : ℝ) ≤ δ * n := h1.trans (hAc.trans (mul_le_mul_of_nonneg_right hηb hnR))
        rw [compNorm_pT_eq_zero hq1 (typ_roundsOut hP m j _) ht h2]
        norm_num
      rw [h0]
      exact mul_nonneg (by linarith only [hD₂]) (sq_nonneg _)
  have h9 := Finset.sum_le_sum fun (π : Equiv.Perm (Fin (r + 1 + (r' + 1)))) (_ : π ∈ Finset.univ) => hπ π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h9
  rw [hF]
  linarith only [h9]

/-! ## The rounds -/

/-- **One round.** If the partitions with a very large block are bounded by `D N`, a constant number `m` of layers decreases
the exponent `h` by `c n`. This holds for every operator `Z`. -/
theorem exists_round {q : ℕ} (hq : 2 ≤ q) (t : ℕ) {η : ℝ} (hη : 0 < η) : ∃ (c : ℝ) (m : ℕ), 0 < c ∧
    ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Z : SecOp n q t 0 α) (D N h : ℝ), 2 ≤ n → Even n → 0 ≤ D → 0 < N →
      (∀ Qs : List (Finset (Fin n)), ValidP Qs → ∀ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n → hsN (partCE t α Qs Z) ≤ D * N) →
      hsN Z ≤ (D + Real.exp h) * N →
        hsN (matchOut t 0 α n m Z) ≤ (D + Real.exp (h - c * n + 1)) * N := by
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < η / 2400 by positivity)
    (show (1 - 1 / 4000 : ℝ) < 1 by norm_num)
  refine ⟨η / 800, i + 1, by positivity, ?_⟩
  intro n α _ _ Z D N h hn he hD hN hgiant hZ
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hstart : ∀ Qs : List (Finset (Fin n)), ValidP Qs → hsN (partCE t α Qs (matchOut t 0 α n 0 Z)) ≤
      (D + Real.exp (h - η * n / 400 + crossPot Qs)) * N := by
    intro Qs hQs
    rw [matchOut_zero]
    by_cases hA : ∃ A ∈ Qs, ((Aᶜ).card : ℝ) ≤ η * n
    · obtain ⟨A, hA, hAc⟩ := hA
      refine (hgiant Qs hQs A hA hAc).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
      have h1 := Real.exp_pos (h - η * n / 400 + crossPot Qs)
      linarith only [h1]
    · have h1 := crossPot_ge_of_no_giant (η := η) hQs fun A hA' => not_le.1 fun h' => hA ⟨A, hA', h'⟩
      refine (hsN_map_le (isCondExp_partCE t α hQs.1) Z).trans (hZ.trans (mul_le_mul_of_nonneg_right ?_ hN.le))
      have h2 := Real.exp_le_exp.2 (show h ≤ h - η * n / 400 + crossPot Qs by linarith only [h1])
      linarith only [h2]
  have h1 := hsN_partCE_matchOut_decay_add t α hq hn1 Z 0 hD hN hstart (i + 1) (singlesP n) (validP_singlesP n)
  rw [Nat.zero_add, partCE_singlesP_matchOut_succ t α he] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_exp.2 ?_)) hN.le)
  have hx : (1 - 1 / 4000 : ℝ) ^ (i + 1) ≤ η / 2400 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)).trans hi.le
  have hx0 : (0 : ℝ) ≤ (1 - 1 / 4000) ^ (i + 1) := pow_nonneg (by norm_num) _
  have h3 := mul_le_mul_of_nonneg_left (crossPot_le_three_mul hn1 (validP_singlesP n)) hx0
  have h4 := mul_le_mul_of_nonneg_right hx (mul_nonneg (by norm_num) hnR : (0 : ℝ) ≤ 3 * n)
  linarith only [h3, h4]

/-- **The squared norm after the burn-in and `J` rounds** is at most a constant times the one of the reduced operator. -/
theorem exists_hsN_roundsOut_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {ρ : ℝ} (hρ : 2 / ((q : ℝ) ^ 2 + 1) < ρ) (hρ1 : ρ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (C D : ℝ) (J m n₀ : ℕ), 0 ≤ D ∧
      ∀ (n a : ℕ) (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (α : Type) [Fintype α]
        [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n → IsTrunc (δ * n) P → Y.PosSemidef →
        Typ (δ * n) Y → Real.log n / (2 * Real.log (1 / ρ)) + C ≤ a → a ≤ n →
          hsN (roundsOut P m J (matchOut (r + 1) (r' + 1) α n a Y)) ≤ D * refNorm (pT Y) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  obtain ⟨δ₀, hδ₀, hG⟩ := exists_hsN_partCE_giant_le hq r r' hρ hρ1
  refine ⟨δ₀, hδ₀, fun δ hδ hδ1 => ?_⟩
  obtain ⟨η, C, D, hη, -, hD, hG⟩ := hG δ hδ hδ1
  obtain ⟨c, m, hc, hR⟩ := exists_round hq (r + 1 + (r' + 1)) hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((4 * (r + 1 + (r' + 1)) : ℕ) : ℝ) * Real.log q := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * K / c ≤ J := exists_nat_ge _
  obtain ⟨n₁, hG⟩ := hG J m
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 / c)
  refine ⟨C, D + 1, J, m, max (max n₁ n₂) 2, by linarith only [hD], ?_⟩
  intro n a P α _ _ Y hn he hP hY hT ha ha1
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 2 ≤ n := (le_max_right _ _).trans hn
  have hW : (matchOut (r + 1) (r' + 1) α n a Y).PosSemidef := posSemidef_matchOut (r + 1) (r' + 1) α a hY
  have hN0 : 0 ≤ refNorm (pT Y) := refNorm_nonneg _
  have hexp : (q : ℝ) ^ (4 * (r + 1 + (r' + 1)) * n) = Real.exp (K * n) := by
    have e : K * n = ((4 * (r + 1 + (r' + 1)) * n : ℕ) : ℝ) * Real.log q := by
      rw [hK, Nat.cast_mul (4 * (r + 1 + (r' + 1))) n]
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log hq0]
  rcases hN0.eq_or_lt with h0 | hNpos
  · -- the operator vanishes
    have h1 := hsN_le_index hq1 (posSemidef_roundsOut hP m J hW)
    have h2 := refNorm_pT_roundsOut_le hq1 hP m J hW
    rw [refNorm_pT_matchOut hq1, ← h0] at h2
    have h3 : refNorm (pT (roundsOut P m J (matchOut (r + 1) (r' + 1) α n a Y))) = 0 :=
      le_antisymm h2 (refNorm_nonneg _)
    rw [h3] at h1
    rw [← h0]
    refine h1.trans (le_of_eq ?_)
    ring
  · have hNN : 0 < refNorm (pT Y) ^ 2 := pow_pos hNpos 2
    have key : ∀ j : ℕ, j ≤ J → hsN (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y)) ≤
        (D + Real.exp (K * n - j * (c * n - 1))) * refNorm (pT Y) ^ 2 := by
      intro j
      induction j with
      | zero =>
        intro _
        have h1 := hsN_le_index hq1 hW
        rw [refNorm_pT_matchOut hq1, hexp] at h1
        have h2 : hsN (roundsOut P m 0 (matchOut (r + 1) (r' + 1) α n a Y)) ≤
            hsN (matchOut (r + 1) (r' + 1) α n a Y) := hsN_truncOut_le hP _
        refine h2.trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hNN.le))
        rw [Nat.cast_zero, zero_mul, sub_zero]
        linarith only [hD]
      | succ j ih =>
        intro hj
        have h1 := hR n α (pT (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) D (refNorm (pT Y) ^ 2)
          (K * n - j * (c * n - 1)) hn3 he hD hNN
          (fun Qs hQs A hA hAc => hG n a j P α Y hn1 he hP hY hT ha ha1 (by omega) Qs hQs A hA hAc)
          (by
            rw [hsN_pT]
            exact ih (by omega))
        rw [← pT_matchOut, hsN_pT] at h1
        have h2 : hsN (roundsOut P m (j + 1) (matchOut (r + 1) (r' + 1) α n a Y)) ≤
            hsN (matchOut (r + 1) (r' + 1) α n m (roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y))) :=
          hsN_truncOut_le hP _
        have e : K * n - ((j + 1 : ℕ) : ℝ) * (c * n - 1) = K * n - j * (c * n - 1) - c * n + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rw [e]
        exact h2.trans h1
    refine (key J le_rfl).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.exp_le_one_iff.2 ?_)) hNN.le)
    have h1 : 2 ≤ c * n := by
      have h := hn₂.trans (Nat.cast_le.2 hn2 : (n₂ : ℝ) ≤ n)
      rw [div_le_iff₀ hc] at h
      linarith only [h]
    have h2 : 2 * K ≤ J * c := (div_le_iff₀ hc).1 hJ
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h4 := mul_nonneg (Nat.cast_nonneg J : (0 : ℝ) ≤ J) (by linarith only [h1] : (0 : ℝ) ≤ c * n - 2)
    linarith only [h3, h4]

/-! ## The trace norm of the errors -/

/-- **The error of the truncations** in trace norm. -/
theorem exists_traceNorm_roundsOut_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ c : ℝ, 0 < c ∧ ∀ J m : ℕ, ∃ n₀ : ℕ,
      ∀ (n a : ℕ) (P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) (α : Type) [Fintype α]
        [DecidableEq α] (Y : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n → IsTrunc (δ * n) P → Y.PosSemidef →
        Typ (δ * n) Y → a ≤ n →
          ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n (a + J * m) Y -
            roundsOut P m J (matchOut (r + 1) (r' + 1) α n a Y)) ≤ Real.exp (-c * n) * Y.trace.re := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨δ₀, hδ₀, H⟩ := exists_trunc_small hq r r'
  refine ⟨δ₀, hδ₀, fun δ hδ hδ1 => ?_⟩
  obtain ⟨c, n₁, hc, H⟩ := H δ hδ hδ1
  refine ⟨c / 4, by positivity, fun J m => ?_⟩
  obtain ⟨n₂, h₂⟩ := exists_le_exp (m : ℝ) hc
  obtain ⟨n₃, h₃⟩ := exists_le_exp (2 * ((J : ℝ) + 1)) (show 0 < c / 4 by positivity)
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro n a P α _ _ Y hn he hP hY hT ha
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have haR : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hW : (matchOut (r + 1) (r' + 1) α n a Y).PosSemidef := posSemidef_matchOut (r + 1) (r' + 1) α a hY
  have hτ : 0 ≤ Y.trace.re := (Complex.nonneg_iff.1 hY.trace_nonneg).1
  have haM : (a : ℝ) ≤ Real.exp (c * n) := by
    have h := h₂ n hn2
    have h' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith only [h, h', haR]
  have hmM : (m : ℝ) ≤ Real.exp (c * n) := by
    have h := h₂ n hn2
    linarith only [h, hnR]
  have hwt := fun i : ℕ => (roundIn_weight hq1 hP (Real.exp_pos (-c * n)).le
    (fun T Y' hT' hY' hTyp => H n T P α Y' hn1 he hT' hP hY' hTyp) haM hmM hY hT i).1
  -- the error of one truncation
  have herr : ∀ j : ℕ, ApproxDesign.traceNorm (roundIn P m j (matchOut (r + 1) (r' + 1) α n a Y) -
      roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y)) ≤ 2 * (Real.exp (-(c / 2) * n) * Y.trace.re) := by
    intro j
    rw [roundsOut_eq_truncOut]
    refine (traceNorm_sub_truncOut_le hP (posSemidef_roundIn hP m j hW) (hwt j)).trans
      (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    have h1 := re_trace_roundIn_le hP m j hW
    rw [re_trace_matchOut] at h1
    have h2 : Real.exp (-c * n) * Y.trace.re * Y.trace.re = (Real.exp (-(c / 2) * n) * Y.trace.re) ^ 2 := by
      have e : Real.exp (-c * n) = Real.exp (-(c / 2) * n) * Real.exp (-(c / 2) * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e]
      ring
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le hτ))).trans (le_of_eq ?_)
    rw [h2, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hτ)]
  have key : ∀ j : ℕ, ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n (a + j * m) Y -
      roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y)) ≤
        ((j : ℝ) + 1) * (2 * (Real.exp (-(c / 2) * n) * Y.trace.re)) := by
    intro j
    induction j with
    | zero =>
      have h1 := herr 0
      have e1 : a + 0 * m = a := by rw [Nat.zero_mul, Nat.add_zero]
      have e2 : ((0 : ℕ) : ℝ) + 1 = 1 := by rw [Nat.cast_zero, zero_add]
      rw [e1, e2, one_mul]
      exact h1
    | succ j ih =>
      have h1 := herr (j + 1)
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = roundsOut P m j (matchOut (r + 1) (r' + 1) α n a Y) := ⟨_, rfl⟩
      obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = roundsOut P m (j + 1) (matchOut (r + 1) (r' + 1) α n a Y) := ⟨_, rfl⟩
      have hZp : Z.PosSemidef := by
        rw [hZ]
        exact posSemidef_roundsOut hP m j hW
      have hZp' : Z'.PosSemidef := by
        rw [hZ']
        exact posSemidef_roundsOut hP m (j + 1) hW
      have e1 : roundIn P m (j + 1) (matchOut (r + 1) (r' + 1) α n a Y) = matchOut (r + 1) (r' + 1) α n m Z := by
        rw [hZ]
        rfl
      rw [e1, ← hZ'] at h1
      rw [← hZ] at ih
      rw [← hZ']
      have hV := posSemidef_matchOut (r + 1) (r' + 1) α (a + j * m) hY
      have hh1 := hV.isHermitian.sub hZp.isHermitian
      have hh2 := (posSemidef_matchOut (r + 1) (r' + 1) α m hZp).isHermitian.sub hZp'.isHermitian
      have e2 : matchOut (r + 1) (r' + 1) α n (a + (j + 1) * m) Y - Z' =
          matchOut (r + 1) (r' + 1) α n m (matchOut (r + 1) (r' + 1) α n (a + j * m) Y - Z) +
            (matchOut (r + 1) (r' + 1) α n m Z - Z') := by
        rw [show a + (j + 1) * m = a + j * m + m by ring, matchOut_add (r + 1) (r' + 1) α (a + j * m) m, map_sub,
          sub_add_sub_cancel]
      rw [e2, Nat.cast_add, Nat.cast_one]
      have h2 := traceNorm_add_le (isHermitian_matchOut m hh1) hh2
      have h3 := traceNorm_matchOut_le m hh1
      linarith only [h1, h2, h3, ih]
  refine (key J).trans ?_
  have h4 : 2 * ((J : ℝ) + 1) ≤ Real.exp (c / 4 * n) := by
    have h := h₃ n hn3
    linarith only [h, hnR]
  have h5 : Real.exp (c / 4 * n) * Real.exp (-(c / 2) * n) = Real.exp (-(c / 4) * n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ((J : ℝ) + 1) * (2 * (Real.exp (-(c / 2) * n) * Y.trace.re)) =
        2 * ((J : ℝ) + 1) * (Real.exp (-(c / 2) * n) * Y.trace.re) := by ring
    _ ≤ Real.exp (c / 4 * n) * (Real.exp (-(c / 2) * n) * Y.trace.re) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg (Real.exp_pos _).le hτ)
    _ = Real.exp (-(c / 4) * n) * Y.trace.re := by rw [← mul_assoc, h5]

end StrongKDesign.MatchAdd

end
