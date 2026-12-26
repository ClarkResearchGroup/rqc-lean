import Designs.CutBounds.SignChain
import Designs.CutBounds.SwapOperators
import Designs.Model.RandomSchedule
import RqcLean.Entropy.Pinching.Family

/-!
# The site swap test

Input `|0…0⟩` on two copies of the register, measurement of the swaps of the two copies of every single site, outcome a
set `D` of sites with sign `−1`. The product `chiB B D` of the signs over `B` is the outcome of the swap of the two
copies of `B`.

## Main results

* `siteTest`, `signLaw`: the test and its outcome law on a state.
* `haar_mean`: under Haar the mean of `chiB B` is `haarSwap n q |B|`; `haarSwap_le`: at most `2q/(q²+1)` for a nonempty
  proper set.
* `GateCount.listState`: the averaged state after a fixed list of gates; `GateCount.sum_signLaw_listState`: its outcome
  law is that of the chain `evL` of `Designs/CutBounds/SignChain.lean`.
* `GateCount.haarSwap_le_pull`: after any list of gates the mean of `chiB B` is at least the Haar mean.
* `GateCount.sum_signLaw_le_exp`: for a family of `r` disjoint sets and any list of gates, the sum of the products of
  signs is smaller than its mean `m` by `u` or more with probability at most `e^{−u²/(4V)}`, for every
  `V ≥ (r − m)/(1 − 2q/(q²+1))`.
* `GateCount.tv_siteTest_le`, `GateCount.mean_accept_sub_le`: the two-copy error of a random circuit bounds the distance
  of the outcome laws, for every random schedule.
-/

open Matrix StrongDesign
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open ScaleChain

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

/-- The site swap test. -/
def siteTest (n q : ℕ) [NeZero q] : ParTest n q 2 0 Unit (Fin n → Bool) where
  ρ := pure (zeroTwo n q)
  ρ_psd := posSemidef_pure _
  ρ_trace := trace_pure _
  M := Rqc.patProj (siteAnti q)
  M_psd := posSemidef_patProj
  M_sum := Rqc.sum_patProj _

end Input

/-! ## Means under Haar -/

/-- Means of characters under Haar. -/
theorem haar_mean [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) :
    ∑ s, chiB B (patSet s) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s = haarSwap n q B.card := by
  rw [sum_chiB_signLaw, trace_wallOp_haarCE hq hn B _ (trace_pure _) (trace_wallOp_zero _)]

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

namespace GateCount

open Finset

/-! ## The means are at least the Haar means -/

theorem gateOp_sub (a : ℝ) (e : Edge n) (f g : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    gateOp a e f B - gateOp a e g B = gateOp a e (fun A => f A - g A) B := by
  simp only [gateOp]
  split_ifs <;> ring

/-- One gate does not change the Haar means. -/
theorem gateOp_haarSwap (hq : 2 ≤ q) (hn : 1 ≤ n) (e : Edge n) (B : Finset (Fin n)) :
    gateOp ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e (fun A => haarSwap n q A.card) B = haarSwap n q B.card := by
  have : NeZero q := ⟨by omega⟩
  have h : ∀ A : Finset (Fin n),
      (wallOp Aᶜ * haarCE 2 0 Unit (pure (zeroTwo n q))).trace.re = haarSwap n q A.card :=
    fun A => trace_wallOp_haarCE hq hn A _ (trace_pure _) (trace_wallOp_zero _)
  have h1 := trace_mul_gateCE_wallOp hq B e (haarCE 2 0 Unit (pure (zeroTwo n q)))
  rw [gateCE_haarCE] at h1
  simp only [h] at h1
  exact h1.symm

/-- The difference of the means follows the rule for one gate. -/
theorem pull_cons_sub (hq : 2 ≤ q) (hn : 1 ≤ n) (e : Edge n) (r : List (Edge n)) (B : Finset (Fin n)) :
    pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (e :: r) B - haarSwap n q B.card =
      gateOp ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e
        (fun A => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r A - haarSwap n q A.card) B := by
  have h := gateOp_sub ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) e (pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r)
    (fun A => haarSwap n q A.card) B
  rw [gateOp_haarSwap hq hn] at h
  exact h

/-- The mean after any list of gates is at least the Haar mean. -/
theorem haarSwap_le_pull (hq : 2 ≤ q) (hn : 1 ≤ n) (r : List (Edge n)) (B : Finset (Fin n)) :
    haarSwap n q B.card ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B := by
  induction r generalizing B with
  | nil =>
    have hB : B.card ≤ n := by simpa using card_le_univ B
    show haarSwap n q B.card ≤ 1
    exact haarSwap_le_one hq hB
  | cons e r ih =>
    refine sub_nonneg.1 ?_
    rw [pull_cons_sub hq hn, gateOp]
    have h : ∀ A : Finset (Fin n), 0 ≤ pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r A - haarSwap n q A.card :=
      fun A => sub_nonneg.2 (ih A)
    by_cases hc : IsConflict B e
    · rw [ite_eq_left hc]
      exact mul_nonneg (by positivity) (add_nonneg (h _) (h _))
    · rw [ite_eq_right hc]
      exact h B

/-! ## Three facts about finite laws -/

/-- Chebyshev's inequality for a finite law. -/
theorem sum_filter_le_of_variance {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (f : Ω → ℝ) {m V t : ℝ} (hm : ∑ x, f x * P x = m) (hV : ∑ x, f x ^ 2 * P x - m ^ 2 ≤ V) (ht : 0 < t)
    (A : Finset Ω) (hA : ∀ x ∈ A, t ≤ |f x - m|) : ∑ x ∈ A, P x ≤ V / t ^ 2 := by
  have h1 : ∑ x, (f x - m) ^ 2 * P x = ∑ x, f x ^ 2 * P x - m ^ 2 := by
    have h : ∀ x, (f x - m) ^ 2 * P x = f x ^ 2 * P x - 2 * m * (f x * P x) + m ^ 2 * P x := fun x => by ring
    rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hP1]
    ring
  have h2 : t ^ 2 * ∑ x ∈ A, P x ≤ ∑ x, (f x - m) ^ 2 * P x := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hP x))
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => mul_nonneg (sq_nonneg _) (hP x))
    rw [← sq_abs (f x - m)]
    exact pow_le_pow_left₀ ht.le (hA x hx) 2
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith

/-- The probabilities of an event differ by at most the total variation distance. -/
theorem sum_sub_le_tv {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P Q : Ω → ℝ} (hP1 : ∑ x, P x = 1)
    (hQ1 : ∑ x, Q x = 1) (A : Finset Ω) : ∑ x ∈ A, P x - ∑ x ∈ A, Q x ≤ tv P Q := by
  have h1 : ∑ x ∈ A, (P x - Q x) + ∑ x ∈ Aᶜ, (P x - Q x) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, hP1, hQ1, sub_self]
  have h2 : ∑ x ∈ A, (P x - Q x) ≤ ∑ x ∈ A, |P x - Q x| := sum_le_sum fun x _ => le_abs_self _
  have h3 : -∑ x ∈ Aᶜ, (P x - Q x) ≤ ∑ x ∈ Aᶜ, |P x - Q x| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun x _ => neg_le_abs _
  have h4 := sum_add_sum_compl A fun x => |P x - Q x|
  rw [← sum_sub_distrib]
  unfold tv
  linarith

/-- The exponential Markov inequality for a finite law. -/
theorem sum_filter_le_exp {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (f : Ω → ℝ) {θ u : ℝ}
    (A : Finset Ω) (hA : ∀ x ∈ A, u ≤ θ * f x) :
    ∑ x ∈ A, P x ≤ Real.exp (-u) * ∑ x, Real.exp (θ * f x) * P x := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hP x)))
  have h0 : 0 ≤ -u + θ * f x := by linarith only [hA x hx]
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp h0) (hP x)
  rwa [one_mul, Real.exp_add, mul_assoc] at h

/-! ## The outcome law of a fixed list of gates -/

variable [NeZero q]

/-- The averaged two-copy state after the gates of `l`, from `|0…0⟩`. -/
def listState (q : ℕ) [NeZero q] (l : List (Edge n)) : Matrix (Two n q) (Two n q) ℂ :=
  chanList 2 0 Unit l (pure (zeroTwo n q))

theorem posSemidef_listState (l : List (Edge n)) : (listState q l).PosSemidef :=
  posSemidef_chanList 2 0 Unit l (posSemidef_pure _)

theorem trace_listState (l : List (Edge n)) : (listState q l).trace = 1 := by
  rw [listState, trace_chanList, trace_pure]

theorem trace_wallOp_listState (hq : 2 ≤ q) (r : List (Edge n)) (B : Finset (Fin n)) :
    (wallOp Bᶜ * listState q r.reverse).trace.re = pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) r B := by
  induction r generalizing B with
  | nil =>
    show (wallOp Bᶜ * pure (zeroTwo n q)).trace.re = 1
    rw [trace_wallOp_zero, Complex.one_re]
  | cons e r ih =>
    have h : listState q (e :: r).reverse = gateCE 2 0 Unit e (listState q r.reverse) := by
      rw [listState, List.reverse_cons, chanList_append]
      rfl
    rw [h, trace_mul_gateCE_wallOp hq, pull, gateOp]
    simp only [ih]

theorem sum_chiB_listState (hq : 2 ≤ q) (l : List (Edge n)) (B : Finset (Fin n)) :
    ∑ s, chiB B (patSet s) * signLaw (listState q l) s = pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse B := by
  have h := trace_wallOp_listState hq l.reverse B
  rw [List.reverse_reverse] at h
  rw [sum_chiB_signLaw]
  exact h

/-- The outcome law of the test after the gates of `l` is that of the chain of signs. -/
theorem sum_signLaw_listState (hq : 2 ≤ q) (l : List (Edge n)) (g : Finset (Fin n) → ℝ) :
    ∑ s, g (patSet s) * signLaw (listState q l) s = evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse g := by
  have h : ∑ s, signLaw (listState q l) s • (LinearMap.proj (patSet s) : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) =
      evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse := by
    refine linearMap_ext_chiB fun B => ?_
    rw [evL_chiB, ← sum_chiB_listState hq, LinearMap.sum_apply]
    exact sum_congr rfl fun s _ => by rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm]
  rw [← h, LinearMap.sum_apply]
  exact sum_congr rfl fun s _ => by rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm]

/-- **The lower tail for disjoint sets**, for every list of gates: the probability that the sum of the products of signs
is at most its mean minus `u`. -/
theorem sum_signLaw_le_exp (hq : 2 ≤ q) {ι : Type*} [Fintype ι] {B : ι → Finset (Fin n)}
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (l : List (Edge n)) {u V : ℝ} (hu : 0 ≤ u) (hV : 0 < V)
    (hW : Fintype.card ι - evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse (fun D => ∑ i, chiB (B i) D) ≤
      V * (1 - 2 * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)))) (A : Finset (Fin n → Bool))
    (hA : ∀ s ∈ A, ∑ i, chiB (B i) (patSet s) ≤
      evL ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse (fun D => ∑ i, chiB (B i) D) - u) :
    ∑ s ∈ A, signLaw (listState q l) s ≤ Real.exp (-(u ^ 2 / (4 * V))) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlaw := sum_signLaw_listState hq l
  set a : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 / 2 := by
    rw [ha, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hqr]
  have hmgf := fun θ : ℝ => evL_exp_sum_le hB ha0 ha1 θ l.reverse
  generalize evL a l.reverse (fun D => ∑ i, chiB (B i) D) = m at hW hA hmgf
  set θ : ℝ := u / (2 * V) with hθdef
  have hθ : 0 ≤ θ := div_nonneg hu (by linarith only [hV])
  have h1 := sum_filter_le_exp (P := signLaw (listState q l)) (signLaw_nonneg (posSemidef_listState l))
    (fun s => ∑ i, chiB (B i) (patSet s)) (θ := -θ) (u := -θ * (m - u)) A
    fun s hs => mul_le_mul_of_nonpos_left (hA s hs) (neg_nonpos.2 hθ)
  have h2 : ∑ s, Real.exp (-θ * ∑ i, chiB (B i) (patSet s)) * signLaw (listState q l) s ≤
      Real.exp (-θ * m + (-θ) ^ 2 * ((Fintype.card ι - m) / (1 - 2 * a))) :=
    (hlaw fun D => Real.exp (-θ * ∑ i, chiB (B i) D)).trans_le (hmgf (-θ))
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : (Fintype.card ι - m) / (1 - 2 * a) ≤ V := (div_le_iff₀ (by linarith only [ha1])).2 hW
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)
  have h5 : θ * u - θ ^ 2 * V = u ^ 2 / (4 * V) := by
    rw [hθdef]
    linear_combination (-(u ^ 2 * V⁻¹ / 4)) * mul_inv_cancel₀ hV.ne'
  linarith only [h4, h5]

/-- **The site swap test.** If the two-copy error of the circuit with random schedule `X` against parallel queries is at
most `ε`, then the outcome law of the test, averaged over the schedule, is within `ε` of its law under Haar in total
variation distance. -/
theorem tv_siteTest_le (X : RandomSchedule n) {ε : ℝ} (herr : ParErrLe (randLaw q X) 2 0 ε) :
    tv (fun s => X.mean fun l => signLaw (listState q l) s)
      (signLaw (haarCE 2 0 Unit (pure (zeroTwo n q)))) ≤ ε := by
  have hlaw : ∀ s, randLaw q X (fun U => parProb (siteTest n q) U s) =
      X.mean fun l => signLaw (listState q l) s := by
    intro s
    have h : ∀ l : List (Edge n), lawAvg (q := q) l.get (fun U => parProb (siteTest n q) U s) =
        signLaw (listState q l) s := by
      intro l
      rw [lawAvg_parProb, circChan_eq_chanList, List.ofFn_get]
      rfl
    unfold randLaw
    simp only [h]
  have h := herr Unit (Fin n → Bool) (siteTest n q)
  unfold parErr at h
  simp only [hlaw, haarLaw_parProb] at h
  exact h

/-- Every set `A` of outcomes separates the circuit from Haar by at most the two-copy error. -/
theorem mean_accept_sub_le (X : RandomSchedule n) {ε : ℝ} (herr : ParErrLe (randLaw q X) 2 0 ε)
    (A : Finset (Fin n → Bool)) :
    X.mean (fun l => ∑ s ∈ A, signLaw (listState q l) s) -
      ∑ s ∈ A, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s ≤ ε := by
  have hP1 : ∑ s, X.mean (fun l => signLaw (listState q l) s) = 1 := by
    rw [← X.mean_sum]
    exact RandomSchedule.mean_eq_const X fun _ _ => sum_signLaw (trace_listState _)
  have hQ1 : ∑ s, signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s = 1 :=
    sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])
  rw [X.mean_sum]
  exact (sum_sub_le_tv hP1 hQ1 A).trans (tv_siteTest_le X herr)

end GateCount

end StrongKDesign

end
