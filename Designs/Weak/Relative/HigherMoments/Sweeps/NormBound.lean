import RqcLean.Matrix.Functions.NegativePart
import Designs.Weak.Relative.HigherMoments.Sweeps.ChoiState
import Designs.Model.LayeredSweep
import Designs.Operational.ChoiForms

/-!
# The operator-norm bound for the state of two copies

`e = E_left ω` is the twirl of the left copy applied to the entangled state `ω` of two copies of the sites. This file bounds
`ω(t) - e` in operator norm, where `ω(t)` is the state after `t` sweeps on the left copy.

## Main results

* `abs_main`: smoothing before and after a contraction in Hilbert–Schmidt norm;
* `op_bound_large`: the bound for `4 l + s` sweeps, by `l` sweeps on two copies, `s` sweeps on the left copy and `l` sweeps on
  two copies;
* `op_bound_small`: the bound by the Hilbert–Schmidt norm alone, used for small systems;
* `weakRelLe_of_op`: the relative bound for the Choi matrices, with arbitrary gates before and after the sweeps.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hsN_conjDiag {U : Matrix ι ι ℂ} (h1 : Uᴴ * U = 1) (x : ι → ℝ) : hsN (Rqc.conjDiag U x) = ∑ i, x i ^ 2 := by
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.1 h1
  rw [← hsN_conj h2]
  have h3 : Uᴴ * Rqc.conjDiag U x * U = diagonal fun i => (x i : ℂ) := by
    unfold Rqc.conjDiag
    calc Uᴴ * (U * diagonal (fun i => (x i : ℂ)) * Uᴴ) * U = (Uᴴ * U) * diagonal (fun i => (x i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [h3, hsN_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ hj, norm_zero]; norm_num)
    (fun h => absurd (Finset.mem_univ _) h), diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The positive and the negative part, with their Hilbert–Schmidt norms. -/
theorem exists_jordan_hsN {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ P Q : Matrix ι ι ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ X = P - Q ∧ hsN P ≤ hsN X ∧ hsN Q ≤ hsN X := by
  have hU : (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hX.eigenvectorUnitary.2
  have hXn : hsN X = ∑ i, hX.eigenvalues i ^ 2 := by
    conv_lhs => rw [Rqc.spec_eq hX]
    exact hsN_conjDiag hU _
  refine ⟨Rqc.matPosPart hX, Rqc.matNegPart hX, Rqc.posSemidef_matPosPart hX, Rqc.posSemidef_matNegPart hX,
    (Rqc.matPosPart_sub_matNegPart hX).symm, ?_, ?_⟩
  · rw [hXn, Rqc.matPosPart, hsN_conjDiag hU]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]; nlinarith [sq_nonneg (hX.eigenvalues i)]
  · rw [hXn, Rqc.matNegPart, hsN_conjDiag hU]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_right (by linarith)]; nlinarith [sq_nonneg (hX.eigenvalues i)]
    · rw [max_eq_left (by linarith), neg_sq]

/-- The Hilbert–Schmidt norm bounds the operator norm. -/
theorem le_of_hsN_psd {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (h : hsN P ≤ c ^ 2) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - P).PosSemidef := by
  obtain ⟨U, μ, hU⟩ := exists_diagBy hP
  have h1 : (c : ℂ) • (1 : Matrix ι ι ℂ) = Rqc.conjDiag U fun _ => c := by
    unfold Rqc.conjDiag
    have : diagonal (fun _ : ι => (c : ℂ)) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by rw [Matrix.smul_one_eq_diagonal]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.left]
  have h2 : P = Rqc.conjDiag U μ := hU.eq
  rw [h1, h2, Rqc.conjDiag_sub]
  refine Rqc.posSemidef_conjDiag _ fun i => ?_
  rw [hU.hsN_eq] at h
  have h3 : μ i ^ 2 ≤ c ^ 2 := (Finset.single_le_sum (f := fun i => μ i ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans h
  have := abs_le_of_sq_le_sq' h3 hc
  linarith [this.2]

omit [Fintype ι] in
theorem abs_of_parts {P Q : Matrix ι ι ℂ} {c : ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h1 : ((c : ℂ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) (h2 : ((c : ℂ) • (1 : Matrix ι ι ℂ) - Q).PosSemidef) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - (P - Q)).PosSemidef ∧ ((c : ℂ) • (1 : Matrix ι ι ℂ) + (P - Q)).PosSemidef := by
  constructor
  · have := h1.add hQ
    rwa [show (c : ℂ) • (1 : Matrix ι ι ℂ) - P + Q = (c : ℂ) • (1 : Matrix ι ι ℂ) - (P - Q) by abel] at this
  · have := h2.add hP
    rwa [show (c : ℂ) • (1 : Matrix ι ι ℂ) - Q + P = (c : ℂ) • (1 : Matrix ι ι ℂ) + (P - Q) by abel] at this

theorem abs_le_of_hsN {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (h : hsN X ≤ c ^ 2) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - X).PosSemidef ∧ ((c : ℂ) • (1 : Matrix ι ι ℂ) + X).PosSemidef := by
  obtain ⟨P, Q, hP, hQ, rfl, h1, h2⟩ := exists_jordan_hsN hX
  exact abs_of_parts hP hQ (le_of_hsN_psd hP hc (h1.trans h)) (le_of_hsN_psd hQ hc (h2.trans h))

variable [Nonempty ι] {S S' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {W W' : HS ι →L[ℂ] HS ι} {s : ℝ} {m : ℕ}

/-- The constant of `l` smoothing steps in dimension `d`. -/
def smK (s : ℝ) (m l : ℕ) (d : ℝ) : ℝ := stepK s ^ (4 * m) * d ^ ((1 - 1 / (4 * m : ℝ)) ^ l - 1)

theorem smK_nonneg (hs : 1 < s) (m l : ℕ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ smK s m l d :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_stepK hs)) _) (Real.rpow_nonneg hd _)

/-- Smoothing of a Hermitian matrix. -/
theorem smooth_abs (h : SmoothHyp S W s m) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (l : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hM2 : smK s m l (Fintype.card ι) * hsN X ≤ M ^ 2) :
    ((M : ℂ) • (1 : Matrix ι ι ℂ) - S^[l] X).PosSemidef ∧ ((M : ℂ) • (1 : Matrix ι ι ℂ) + S^[l] X).PosSemidef := by
  obtain ⟨P, Q, hP, hQ, hPQ, h1, h2⟩ := exists_jordan_hsN hX
  have hK := smK_nonneg h.one_lt m l (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  have h3 : S^[l] X = S^[l] P - S^[l] Q := by rw [hPQ, iterate_map_sub]
  rw [h3]
  exact abs_of_parts (posSemidef_iterate h.pos hP l) (posSemidef_iterate h.pos hQ l)
    (smoothing h hP l hM ((mul_le_mul_of_nonneg_left h1 hK).trans hM2))
    (smoothing h hQ l hM ((mul_le_mul_of_nonneg_left h2 hK).trans hM2))

/-- Smoothing by duality: the Hilbert–Schmidt norm of a smoothed state. -/
theorem smooth_dual (hS : ∀ X, X.PosSemidef → (S X).PosSemidef) (h : SmoothHyp S' W' s m)
    (hadj : ∀ X Y, Rqc.hsRe (S X) Y = Rqc.hsRe X (S' Y)) {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) (l : ℕ) :
    hsN (S^[l] ω) ≤ smK s m l (Fintype.card ι) * ω.trace.re ^ 2 := by
  have hK := smK_nonneg h.one_lt m l (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  set K := smK s m l (Fintype.card ι) with hKdef
  have hadj' : ∀ (l : ℕ) X Y, Rqc.hsRe (S^[l] X) Y = Rqc.hsRe X (S'^[l] Y) := by
    intro l
    induction l with
    | zero => intro X Y; rfl
    | succ l ih => intro X Y; rw [Function.iterate_succ_apply, ih, hadj, Function.iterate_succ_apply' (⇑S')]
  set y := S^[l] ω with hy
  have hyp : y.PosSemidef := posSemidef_iterate hS hω l
  have hn := hsN_nonneg y
  have h1 := smoothing h hyp l (Real.sqrt_nonneg (K * hsN y)) (by rw [Real.sq_sqrt (mul_nonneg hK hn)]; exact le_rfl)
  have h2 : hsN y ≤ Real.sqrt (K * hsN y) * ω.trace.re := by
    have h3 : hsN y = (ω * S'^[l] y).trace.re := by
      have := hadj' l ω y
      rw [Rqc.hsRe, Rqc.hsRe, hω.1.eq] at this
      exact this
    have h4 := re_trace_mul_nonneg hω h1
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul] at h4
    linarith
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h5 : hsN y ^ 2 ≤ (K * hsN y) * ω.trace.re ^ 2 := by
      have := pow_le_pow_left₀ hn h2 2
      rwa [mul_pow, Real.sq_sqrt (mul_nonneg hK hn)] at this
    refine le_of_mul_le_mul_right ?_ h0
    nlinarith

/-- **Smoothing, contraction, smoothing.** -/
theorem abs_main (h : SmoothHyp S W s m) (h' : SmoothHyp S' W' s m)
    (hadj : ∀ X Y, Rqc.hsRe (S X) Y = Rqc.hsRe X (S' Y)) {ω e : Matrix ι ι ℂ} (hω : ω.PosSemidef) (he : S e = e)
    {l : ℕ} {z : Matrix ι ι ℂ} (hz : (z - e).IsHermitian) {r : ℝ} (hr : 0 ≤ r) (hcon : hsN (z - e) ≤ r * hsN (S^[l] ω))
    {M : ℝ} (hM : 0 ≤ M)
    (hM2 : smK s m l (Fintype.card ι) * (r * (smK s m l (Fintype.card ι) * ω.trace.re ^ 2)) ≤ M ^ 2) :
    ((M : ℂ) • (1 : Matrix ι ι ℂ) - (S^[l] z - e)).PosSemidef ∧
      ((M : ℂ) • (1 : Matrix ι ι ℂ) + (S^[l] z - e)).PosSemidef := by
  have hK := smK_nonneg h.one_lt m l (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  have h1 : S^[l] z - e = S^[l] (z - e) := by rw [iterate_map_sub, Function.iterate_fixed he]
  rw [h1]
  refine smooth_abs h hz l hM (le_trans (mul_le_mul_of_nonneg_left (hcon.trans ?_) hK) hM2)
  exact mul_le_mul_of_nonneg_left (smooth_dual h.pos h' hadj hω l) hr

end Abstract

section Concrete

variable {n q : ℕ} (k : ℕ)

theorem hsRe_chanList {N : ℕ} (α : Type*) [Fintype α] [DecidableEq α] : ∀ (l : List (Edge N))
    (X Y : Matrix (PReg N q k 0 × α) (PReg N q k 0 × α) ℂ),
    Rqc.hsRe (chanList k 0 α l X) Y = Rqc.hsRe X (chanList k 0 α l.reverse Y)
  | [], _, _ => rfl
  | e :: l, X, Y => by
    rw [chanList_cons, hsRe_chanList α l, Rqc.hsRe_condExp (isCondExp_gateCE k 0 α e), List.reverse_cons,
      chanList_append]
    rfl

theorem dblSweep_adj (B : List (Edge n)) (X Y : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) :
    Rqc.hsRe (chanList k 0 Unit (dblSweep B) X) Y = Rqc.hsRe X (chanList k 0 Unit (dblSweep B.reverse) Y) := by
  rw [hsRe_chanList, dblSweep, List.reverse_append, ← List.map_reverse, ← List.map_reverse, dblSweep, chanList_append_comm]
  intro e he f hf
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  obtain ⟨f', _, rfl⟩ := List.mem_map.1 hf
  rintro (h | h | h | h) <;> exact inL_ne_inR _ _ h.symm

theorem isHermitian_lw_sub (a : List (Edge n)) : (lw (q := q) k a - lE n q k (dblOmega k)).IsHermitian :=
  (posSemidef_chanList k 0 Unit _ (posSemidef_dblOmega k)).1.sub
    ((isCondExp_regionCE k 0 Unit _).posSemidef _ (posSemidef_dblOmega k)).1

theorem left_contraction {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) (hn : 2 ≤ n) {D : ℕ} (hD : 1 ≤ D)
    {B : List (Edge n)} (hB : IsWindow B) (hBD : SiteLe D B) (s : ℕ) (a : List (Edge n)) :
    hsN (lw (q := q) k (a ++ (List.replicate s B).flatten) - lE n q k (dblOmega k)) ≤
      sweepRate (2 * D) γ ^ s * hsN (lw (q := q) k a) := by
  have h1 := sweep_contraction_region (q := q) k 0 Unit (inL n) hγ hgap (by omega) (by omega) hD hn hB hBD s (lw k a)
  rw [← List.map_replicate, ← List.map_flatten, lw_append] at h1
  rwa [← lE_lw k a]

/-- The bound by the Hilbert–Schmidt norm alone. -/
theorem op_bound_small {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) (hn : 2 ≤ n) {D : ℕ} (hD : 1 ≤ D)
    {B : List (Edge n)} (hB : IsWindow B) (hBD : SiteLe D B) (t : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hM2 : sweepRate (2 * D) γ ^ t * (((q : ℝ) ^ n) ^ k) ^ 2 ≤ M ^ 2) :
    ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) -
        (lw k (List.replicate t B).flatten - lE n q k (dblOmega k))).PosSemidef ∧
      ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) +
        (lw k (List.replicate t B).flatten - lE n q k (dblOmega k))).PosSemidef := by
  refine abs_le_of_hsN (isHermitian_lw_sub k _) hM (le_trans ?_ hM2)
  have h := left_contraction k hγ hgap hk hn hD hB hBD t []
  rw [List.nil_append] at h
  refine h.trans (le_of_eq ?_)
  rw [← hsN_dblOmega (n := n) (q := q) k]
  rfl

/-- **The bound for `4 l + s` sweeps.** -/
theorem op_bound_large (hq : 1 ≤ q) {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {D χ : ℕ} (hD : 1 ≤ D) {B : List (Edge n)} (hB : IsWindow B) (hBD : SiteLe D B)
    (hBL : ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint)
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hb : 24 * k ^ 2 ≤ q ^ b) {m : ℕ} (hm : 1 ≤ m)
    (hmG : 4 * glueG q k b ^ 2 * k.factorial ≤ wS D χ γ ^ (4 * m)) (l s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hM2 : smK (wS D χ γ) m l ((((q : ℝ) ^ n) ^ k) ^ 2) * (sweepRate (2 * D) γ ^ s *
      (smK (wS D χ γ) m l ((((q : ℝ) ^ n) ^ k) ^ 2) * (((q : ℝ) ^ n) ^ k) ^ 2)) ≤ M ^ 2) :
    ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) -
        (lw k (List.replicate (4 * l + s) B).flatten - lE n q k (dblOmega k))).PosSemidef ∧
      ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) +
        (lw k (List.replicate (4 * l + s) B).flatten - lE n q k (dblOmega k))).PosSemidef := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨VP⟩ := vPath_exists hn hB
  obtain ⟨VP'⟩ := vPath_exists hn (isWindow_reverse hB)
  obtain ⟨W, h⟩ := smoothHyp_sweep hq hγ hgap hk hD hBD hBL VP hb1 hbn hb hm hmG
  obtain ⟨W', h'⟩ := smoothHyp_sweep hq hγ hgap hk hD hBD.reverse (layers_reverse hBL) VP' hb1 hbn hb hm hmG
  set R : ℕ → List (Edge n) := fun j => (List.replicate j B).flatten with hR
  have hRadd : ∀ i j, R i ++ R j = R (i + j) := fun i j => by
    simp only [hR]
    rw [List.replicate_add, List.flatten_append]
  have hcard : (Fintype.card (PReg (n + n) q k 0 × Unit) : ℝ) = (((q : ℝ) ^ n) ^ k) ^ 2 := by
    rw [card_preg]
    push_cast
    ring
  have h0 : dblOmega (n := n) (q := q) k = lw k [] := rfl
  have hy : (chanList k 0 Unit (dblSweep B))^[l] (dblOmega (n := n) (q := q) k) = lw k (R (l + l)) := by
    rw [h0, iterate_dblSweep, List.nil_append]
    exact congrArg (lw k) (hRadd l l)
  have hfin : (chanList k 0 Unit (dblSweep B))^[l] (lw (q := q) k (R (l + l) ++ R s)) = lw k (R (4 * l + s)) := by
    rw [iterate_dblSweep]
    refine congrArg (lw k) ?_
    show R l ++ ((R (l + l) ++ R s) ++ R l) = _
    rw [hRadd, hRadd, hRadd]
    congr 1
    omega
  have hmain := abs_main h h' (dblSweep_adj k B) (posSemidef_dblOmega k) (dblSweep_lE k B) (l := l)
    (z := lw k (R (l + l) ++ R s)) (isHermitian_lw_sub k _) (r := sweepRate (2 * D) γ ^ s)
    (pow_nonneg (sweepRate_nonneg _ _) _) (by
      rw [hy]
      exact left_contraction k hγ hgap hk hn hD hB hBD s (R (l + l))) hM (by rw [hcard, trace_dblOmega]; exact hM2)
  rwa [hfin] at hmain

/-- A positive unital map that fixes `e` preserves the bound for `X - e`. -/
theorem bound_chanList {N : ℕ} (l : List (Edge N)) {X e : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ}
    (he : chanList k 0 Unit l e = e) {c : ℂ}
    (h : (c • (1 : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) - (X - e)).PosSemidef ∧
      (c • (1 : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) + (X - e)).PosSemidef) :
    (c • (1 : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) - (chanList k 0 Unit l X - e)).PosSemidef ∧
      (c • (1 : Matrix (PReg N q k 0 × Unit) (PReg N q k 0 × Unit) ℂ) + (chanList k 0 Unit l X - e)).PosSemidef := by
  have h1 := posSemidef_chanList k 0 Unit l h.1
  have h2 := posSemidef_chanList k 0 Unit l h.2
  rw [map_sub, map_smul, chanList_one, map_sub, he] at h1
  rw [map_add, map_smul, chanList_one, map_sub, he] at h2
  exact ⟨h1, h2⟩

/-- **The relative bound from the operator-norm bound on two copies.** -/
theorem weakRelLe_of_op (hq : 1 ≤ q) {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {B : List (Edge n)} (hB : FiresOnce G B) {L : ℕ} {S : Fin L → Edge n} {a W₀ W₁ : List (Edge n)}
    (hS : List.ofFn S = W₀ ++ a ++ W₁) {M ε : ℝ} (hM : 0 ≤ M) (hε : M * ((q : ℝ) ^ n) ^ k ≤ ε)
    (h : ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) -
        (lw k a - lE n q k (dblOmega k))).PosSemidef ∧
      ((M : ℂ) • (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ) +
        (lw k a - lE n q k (dblOmega k))).PosSemidef) : RelDesignLe q k S ε := by
  have h1 := bound_chanList k _ (chanList_inR_lE k W₀.reverse) h
  rw [chanList_inR_lw, List.reverse_reverse] at h1
  have h2 := bound_chanList k _ (chanList_inL_lE k W₁ (dblOmega k)) h1
  rw [lw_append, ← hS] at h2
  have hone : (1 : Matrix (PReg (n + n) q k 0 × Unit) (PReg (n + n) q k 0 × Unit) ℂ).submatrix (dblIdx k) (dblIdx k) =
      (1 : Matrix (TIdx n q k) (TIdx n q k) ℂ) := by
    ext s t
    simp only [Matrix.submatrix_apply, Matrix.one_apply, (dblIdx_injective k).eq_iff]
  refine weakRelLe_of_bound k hq S hM hε ?_ ?_
  · rw [lawChoi_eq_dbl, haarChoi_eq_dbl k hγ hgap hk hn hG hD hB, ← hone]
    exact h2.1.submatrix (dblIdx k)
  · rw [lawChoi_eq_dbl, haarChoi_eq_dbl k hγ hgap hk hn hG hD hB, ← hone]
    exact h2.2.submatrix (dblIdx k)

end Concrete

end IntervalProj

end StrongKDesign

end
