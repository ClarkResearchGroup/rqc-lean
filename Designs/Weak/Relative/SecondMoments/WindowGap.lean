import Designs.CutBounds.SiteTest
import Designs.CutBounds.SiteTwirl
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap

/-!
# The spectral gap for two copies of every circuit that connects all sites: proof

Proofs of `TwoCopyWindowGap` and `TwoCopyWindowProductGap` (`Results/SpectralGap.lean`). Let `M` be the two-copy average
of a window, a list of gates that connects all `n` sites, let `E` be the global twirl, and let
`μ = 2q/(q² + 1) · cos(π/n)`. Then `‖M X - E X‖² ≤ μ² ‖X‖²`.

## Proof

For a set `S` of sites let `F_S` be the operator that swaps the two copies of every site outside `S` (`wallOp S`), and
let `a_S(X) = tr(F_S X)` (`wallPair`).

1. *One gate.* A gate with both sites or no site in `S` does not change `a_S`. A gate with exactly one site in `S`
   replaces `a_S` by `q/(q² + 1) (a_{S ∪ e} + a_{S \ e})`. The sets `S ∪ e` and `S \ e` have one site more and one site
   less than `S`, and `sin(π(s + 1)/n) + sin(π(s - 1)/n) = 2 cos(π/n) sin(πs/n)`. So a bound
   `|a_S| ≤ c sin(π|S|/n)` for all `S` (`SineBound`) improves at `S` by the factor `μ`.
2. *One window.* If `E X = 0`, then `a_S = 0` for `S = ∅` and for the set of all sites, where the sine vanishes. For
   every other `S` the window contains a gate with exactly one site in `S`. So one window improves the bound by the
   factor `μ` at every `S`.
3. *From the pairings to the norm.* After a circuit with a gate at every site, the one-site twirls fix the matrix, and
   the pairings `a_S` determine it (`ext_of_wallOp`). All norms on this finite-dimensional space are equivalent. Hence
   `‖M' X‖² ≤ C μ^(2m)` for a circuit made of `m` windows, where `C` may depend on `n`, `q` and `X` but not on `m`.
4. *The constant disappears* by `hsN_chanList_le_of_mirrorPow`, as for every number of copies.

A reference system `R` does not matter: `X` is a family of matrices on the two copies, one for each pair of states of
`R`, and `M` and `E` act on each of them (`sqNorm_moment_sub_le_of_unit`).

## Main results

* `twoCopyRate q n`: the constant `μ`.
* `setSine_union_add_sdiff`: step 1 for the sine. `sineGain_of_isWindow`: step 2. `exists_hsN_le_wallPair`: step 3.
* **`hsN_chanList_two_le`**: `‖M X‖² ≤ μ² ‖X‖²` if `E X = 0`.
* **`twoCopyWindowProductGap : TwoCopyWindowProductGap`**, **`twoCopyWindowGap : TwoCopyWindowGap`**.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw)

variable {n q : ℕ}

/-! ## The sine of the number of sites -/

/-- `2q/(q² + 1) · cos(π/n)`. -/
def twoCopyRate (q n : ℕ) : ℝ := 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n)

/-- `sin(π |S|/n)`. -/
def setSine (S : Finset (Fin n)) : ℝ := Real.sin (S.card * (Real.pi / n))

theorem cos_pi_div_nonneg (hn : 2 ≤ n) : 0 ≤ Real.cos (Real.pi / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have := Real.pi_pos
    have : 0 ≤ Real.pi / n := by positivity
    linarith
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'

theorem twoCopyRate_nonneg (hn : 2 ≤ n) : 0 ≤ twoCopyRate q n :=
  mul_nonneg (by positivity) (cos_pi_div_nonneg hn)

theorem twoCopyRate_le_one (hn : 2 ≤ n) : twoCopyRate q n ≤ 1 := by
  refine (mul_le_of_le_one_left (cos_pi_div_nonneg hn) ?_).trans (Real.cos_le_one _)
  rw [div_le_one (by positivity)]
  linarith only [sq_nonneg ((q : ℝ) - 1)]

theorem setSine_nonneg (S : Finset (Fin n)) : 0 ≤ setSine S := by
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [setSine]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity) ?_
  rw [mul_div_assoc', div_le_iff₀ hn', mul_comm]
  exact mul_le_mul_of_nonneg_left hc Real.pi_pos.le

theorem setSine_pos {S : Finset (Fin n)} (hS : ¬ Absorbed S) : 0 < setSine S := by
  have h0 : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hS (Or.inl h))
  have h1 : S.card < n := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra h
      exact hS (Or.inr (Finset.eq_univ_iff_forall.2 fun x => by_contra fun hx => h ⟨x, hx⟩))
    have h := Finset.card_lt_univ_of_notMem hx
    rwa [Fintype.card_fin] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast h0.trans h1
  have h0' : (0 : ℝ) < S.card := by exact_mod_cast h0
  have h1' : (S.card : ℝ) < n := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
  rw [mul_div_assoc', div_lt_iff₀ hn', mul_comm]
  exact mul_lt_mul_of_pos_left h1' Real.pi_pos

/-- **The sine is an eigenfunction of the walk of a crossing gate**: the gate adds a site to `S` or removes one. -/
theorem setSine_union_add_sdiff {S : Finset (Fin n)} {e : Edge n} (he : IsConflict S e) :
    setSine (S ∪ {e.1.1, e.1.2}) + setSine (S \ {e.1.1, e.1.2}) = 2 * Real.cos (Real.pi / n) * setSine S := by
  have h : (S ∪ {e.1.1, e.1.2}).card = S.card + 1 ∧ (S \ {e.1.1, e.1.2}).card + 1 = S.card := by
    rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union, Finset.sdiff_insert,
      Finset.sdiff_singleton_eq_erase]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1), Finset.erase_eq_of_notMem h2]
      exact ⟨Finset.card_insert_of_notMem h2, Finset.card_erase_add_one h1⟩
    · rw [Finset.insert_eq_of_mem h2, Finset.erase_eq_of_notMem fun h => h1 (Finset.mem_of_mem_erase h)]
      exact ⟨Finset.card_insert_of_notMem h1, Finset.card_erase_add_one h2⟩
  have h2 : ((S \ {e.1.1, e.1.2}).card : ℝ) = S.card - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h.2
  unfold setSine
  rw [h.1, h2]
  push_cast
  rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
  ring

/-! ## Pairings with the swaps -/

/-- The pairing of `X` with the swap `wallOp S`. -/
def wallPair (X : TwoMat n q) (S : Finset (Fin n)) : ℂ := (wallOp S * X).trace

theorem wallPair_gateCE (e : Edge n) (X : TwoMat n q) (S : Finset (Fin n)) :
    wallPair (gateCE 2 0 Unit e X) S = (gateCE 2 0 Unit e (wallOp S) * X).trace :=
  ((isCondExp_gateCE 2 0 Unit e).trace_mul (wallOp S) X).symm

theorem wallPair_gateCE_of_not_isConflict {e : Edge n} {S : Finset (Fin n)} (he : ¬ IsConflict S e) (X : TwoMat n q) :
    wallPair (gateCE 2 0 Unit e X) S = wallPair X S := by
  rw [wallPair_gateCE, gateCE_wallOp S e he]
  rfl

/-- **The rule for two copies.** A gate with exactly one site in `S` replaces the pairing with `S` by `q/(q² + 1)` times
the sum of the pairings with `S ∪ e` and `S \ e`. -/
theorem wallPair_gateCE_of_isConflict (hq : 2 ≤ q) {e : Edge n} {S : Finset (Fin n)} (he : IsConflict S e)
    (X : TwoMat n q) : wallPair (gateCE 2 0 Unit e X) S =
      (((q : ℝ) / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) *
        (wallPair X (S ∪ {e.1.1, e.1.2}) + wallPair X (S \ {e.1.1, e.1.2})) := by
  rw [wallPair_gateCE, gateCE_wallOp_cross hq he, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.trace_add, smul_eq_mul]
  push_cast
  rfl

theorem norm_wallPair_gateCE_le (hq : 2 ≤ q) {e : Edge n} {S : Finset (Fin n)} (he : IsConflict S e) (X : TwoMat n q) :
    ‖wallPair (gateCE 2 0 Unit e X) S‖ ≤
      (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (‖wallPair X (S ∪ {e.1.1, e.1.2})‖ + ‖wallPair X (S \ {e.1.1, e.1.2})‖) := by
  rw [wallPair_gateCE_of_isConflict hq he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- If `E X = 0`, then the pairings with the identity and with the global swap vanish. -/
theorem wallPair_eq_zero_of_absorbed {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) {S : Finset (Fin n)}
    (hS : Absorbed S) : wallPair X S = 0 := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  have h : haarCE 2 0 Unit (wallOp (q := q) S) = wallOp S := by
    rcases hS with rfl | rfl
    · exact haarCE_wallOp_empty
    · rw [wallOp_univ]
      exact hE.map_one
  have h1 := hE.trace_mul (wallOp S) X
  rw [h, hX, Matrix.mul_zero, Matrix.trace_zero] at h1
  exact h1

/-! ## One window -/

/-- `|tr(wallOp S · X)| ≤ c sin(π |S|/n)` for every set `S` of sites. -/
def SineBound (c : ℝ) (X : TwoMat n q) : Prop := ∀ S : Finset (Fin n), ‖wallPair X S‖ ≤ c * setSine S

/-- A gate that crosses `S` improves the bound at `S` by the factor `2q/(q² + 1) · cos(π/n)`. -/
theorem SineBound.norm_gateCE_le (hq : 2 ≤ q) {c : ℝ} {X : TwoMat n q} (h : SineBound c X) {e : Edge n}
    {S : Finset (Fin n)} (he : IsConflict S e) :
    ‖wallPair (gateCE 2 0 Unit e X) S‖ ≤ twoCopyRate q n * c * setSine S := by
  refine (norm_wallPair_gateCE_le hq he X).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (h (S ∪ {e.1.1, e.1.2})) (h (S \ {e.1.1, e.1.2})))
    (by positivity : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1))
  rw [← mul_add, setSine_union_add_sdiff he] at h1
  refine h1.trans (le_of_eq ?_)
  unfold twoCopyRate
  ring

/-- A gate keeps the bound, and a gate that crosses `S` improves it at `S`. -/
theorem SineBound.chanList (hq : 2 ≤ q) (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) {X : TwoMat n q} (h : SineBound c X)
    (l : List (Edge n)) : SineBound c (chanList 2 0 Unit l X) ∧ ∀ S, (∃ e ∈ l, IsConflict S e) →
      ‖wallPair (StrongKDesign.chanList 2 0 Unit l X) S‖ ≤ twoCopyRate q n * c * setSine S := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨h, fun S ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
  | append_singleton l e ih =>
    rw [chanList_append, chanList_cons, chanList_nil]
    have hle : ∀ S : Finset (Fin n), twoCopyRate q n * c * setSine S ≤ c * setSine S := fun S =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc (twoCopyRate_le_one hn)) (setSine_nonneg S)
    refine ⟨fun S => ?_, fun S hS => ?_⟩
    · by_cases he : IsConflict S e
      · exact (ih.1.norm_gateCE_le hq he).trans (hle S)
      · rw [wallPair_gateCE_of_not_isConflict he]
        exact ih.1 S
    · by_cases he : IsConflict S e
      · exact ih.1.norm_gateCE_le hq he
      · rw [wallPair_gateCE_of_not_isConflict he]
        obtain ⟨f, hf, hfS⟩ := hS
        refine ih.2 S ⟨f, ?_, hfS⟩
        rcases List.mem_append.1 hf with h' | h'
        · exact h'
        · exact absurd (List.mem_singleton.1 h' ▸ hfS) he

/-- The word `W` improves the bound by `m` factors `2q/(q² + 1) · cos(π/n)`, for every `X` with `E X = 0`. -/
def SineGain (q m : ℕ) (W : List (Edge n)) : Prop :=
  ∀ (c : ℝ) (X : TwoMat n q), 0 ≤ c → haarCE 2 0 Unit X = 0 → SineBound c X →
    SineBound (twoCopyRate q n ^ m * c) (chanList 2 0 Unit W X)

theorem sineGain_of_isWindow (hq : 2 ≤ q) (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W) : SineGain q 1 W := by
  intro c X hc hX h S
  rw [pow_one]
  by_cases hS : Absorbed S
  · rw [wallPair_eq_zero_of_absorbed ((haarCE_chanList 2 0 Unit W X).trans hX) hS, norm_zero]
    exact mul_nonneg (mul_nonneg (twoCopyRate_nonneg hn) hc) (setSine_nonneg S)
  · exact (h.chanList hq hn hc W).2 S (Coins.exists_conflict_of_isWindow hW hS)

theorem SineGain.append (hn : 2 ≤ n) {a b : ℕ} {V W : List (Edge n)} (hV : SineGain q a V) (hW : SineGain q b W) :
    SineGain q (a + b) (V ++ W) := by
  intro c X hc hX h
  rw [chanList_append, add_comm, pow_add, mul_assoc]
  exact hW _ _ (mul_nonneg (pow_nonneg (twoCopyRate_nonneg hn) a) hc) ((haarCE_chanList 2 0 Unit V X).trans hX)
    (hV c X hc hX h)

theorem sineGain_mirrorPow (hn : 2 ≤ n) {W : List (Edge n)} (h : SineGain q 1 W) (h' : SineGain q 1 W.reverse)
    (r : ℕ) : SineGain q (2 ^ r) (mirrorPow W r) ∧ SineGain q (2 ^ r) (mirrorPow W r).reverse := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact ⟨h, h'⟩
  | succ r ih =>
    have h1 := ih.1.append hn ih.2
    rw [← two_mul, ← pow_succ'] at h1
    refine ⟨h1, ?_⟩
    rw [mirrorPow_succ, List.reverse_append, List.reverse_reverse]
    exact h1

/-- Every `X` with `E X = 0` satisfies the bound with some constant. -/
theorem exists_sineBound {X : TwoMat n q} (hX : haarCE 2 0 Unit X = 0) : ∃ c, 0 ≤ c ∧ SineBound c X := by
  have h0 : ∀ S : Finset (Fin n), 0 ≤ ‖wallPair X S‖ / setSine S := fun S =>
    div_nonneg (norm_nonneg _) (setSine_nonneg S)
  refine ⟨∑ S, ‖wallPair X S‖ / setSine S, Finset.sum_nonneg fun S _ => h0 S, fun S => ?_⟩
  by_cases hS : Absorbed S
  · rw [wallPair_eq_zero_of_absorbed hX hS, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun S _ => h0 S) (setSine_nonneg S)
  · rw [← div_le_iff₀ (setSine_pos hS)]
    exact Finset.single_le_sum (f := fun S => ‖wallPair X S‖ / setSine S) (fun S _ => h0 S) (Finset.mem_univ S)

/-! ## The pairings determine the matrix -/

/-- A matrix that every one-site twirl fixes is zero if all its pairings with the swaps vanish. -/
theorem eq_zero_of_wallPair (hq : 2 ≤ q) {Y : TwoMat n q} (hY : ∀ k, regionCE 2 0 Unit {k} Y = Y)
    (h : ∀ S, wallPair Y S = 0) : Y = 0 := by
  have hF : ((LinearMap.toSpanSingleton ℂ (TwoMat n q) Y).comp
      ((Matrix.traceLinearMap (Two n q) ℂ ℂ).comp (LinearMap.mulLeft ℂ Yᴴ)) : Module.End ℂ (TwoMat n q)) = 0 := by
    refine ext_of_wallOp hq (fun k X => ?_) (fun k X => ?_) fun S => ?_
    · show (Yᴴ * regionCE 2 0 Unit {k} X).trace • Y = (Yᴴ * X).trace • Y
      have hE := isCondExp_regionCE (n := n) (q := q) 2 0 Unit {k}
      rw [← hE.trace_mul, hE.map_conjTranspose, hY k]
    · rfl
    · show (Yᴴ * wallOp S).trace • Y = 0
      have h1 : (Yᴴ * wallOp S).trace = star (wallPair Y S) := by
        rw [wallPair, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, wallOp_conjTranspose]
      rw [h1, h S, star_zero, zero_smul]
  have h2 : (Yᴴ * Y).trace • Y = 0 := LinearMap.congr_fun hF Y
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h3
  · exact h3

/-- On the matrices that every one-site twirl fixes, the largest pairing bounds the Hilbert–Schmidt norm. The constant
may depend on `n` and `q`. -/
theorem exists_hsN_le_wallPair (n : ℕ) (hq : 2 ≤ q) : ∃ C : ℝ, ∀ (Y : TwoMat n q) (a : ℝ),
    (∀ k, regionCE 2 0 Unit {k} Y = Y) → (∀ S, ‖wallPair Y S‖ ≤ a) → hsN Y ≤ C * a ^ 2 := by
  let V : Submodule ℂ (TwoMat n q) := ⨅ k, LinearMap.eqLocus (regionCE 2 0 Unit {k}) LinearMap.id
  have hV : ∀ Y : TwoMat n q, Y ∈ V ↔ ∀ k, regionCE 2 0 Unit {k} Y = Y := fun Y => by
    simp only [V, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
  let φ : V →ₗ[ℂ] (Finset (Fin n) → ℂ) := LinearMap.pi fun S =>
    ((Matrix.traceLinearMap (Two n q) ℂ ℂ).comp (LinearMap.mulLeft ℂ (wallOp S))).comp V.subtype
  have hφ : ∀ (Y : V) S, φ Y S = wallPair Y.1 S := fun _ _ => rfl
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro Y hY
    exact Subtype.ext (eq_zero_of_wallPair hq ((hV _).1 Y.2) fun S => (hφ Y S).symm.trans (congrFun hY S))
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hker
  refine ⟨∑ i, ∑ j, (∑ S, ‖(ψ (Pi.single S 1)).1 j i‖) ^ 2, fun Y a hY ha => ?_⟩
  have hrep : Y = ∑ S, wallPair Y S • (ψ (Pi.single S 1)).1 := by
    have h1 : ψ (φ ⟨Y, (hV Y).2 hY⟩) = ⟨Y, (hV Y).2 hY⟩ := LinearMap.congr_fun hψ _
    rw [LinearMap.pi_apply_eq_sum_univ ψ] at h1
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun S _ => ?_)
    rw [Submodule.coe_smul, hφ]
    congr 4
    funext T
    simp [Pi.single_apply, eq_comm]
  rw [hsN_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h3 : Y j i = ∑ S, wallPair Y S * (ψ (Pi.single S 1)).1 j i := by
    conv_lhs => rw [hrep]
    rw [Matrix.sum_apply]
    rfl
  rw [h3, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (ha S) (norm_nonneg _)

/-! ## The contraction -/

/-- **One window contracts.** If `E X = 0`, then `‖M X‖² ≤ (2q/(q² + 1) · cos(π/n))² ‖X‖²` for the average `M` of a
window on two copies. -/
theorem hsN_chanList_two_le (hq : 2 ≤ q) (hn : 2 ≤ n) {W : List (Edge n)} (hW : IsWindow W) {X : TwoMat n q}
    (hX : haarCE 2 0 Unit X = 0) : hsN (chanList 2 0 Unit W X) ≤ twoCopyRate q n ^ 2 * hsN X := by
  rcases (hsN_nonneg X).eq_or_lt with hx | hx
  · have h1 := hsN_chanList_le_hsN Unit W X
    rw [← hx] at h1 ⊢
    rwa [mul_zero]
  obtain ⟨C, hC⟩ := exists_hsN_le_wallPair n hq
  obtain ⟨c, hc, hcX⟩ := exists_sineBound hX
  have hμ := twoCopyRate_nonneg (q := q) hn
  have hC0 : 0 ≤ C * c ^ 2 := by
    have hg := hC (chanList 2 0 Unit (mirrorPow W 0) X) c (fun k => ?_) fun S => ?_
    · exact (hsN_nonneg _).trans hg
    · obtain ⟨e, he, hex⟩ := exists_gate_of_isWindow hn hW k
      exact siteTw_regionCE_singleton_chanList 2 Unit _ ⟨e, mem_mirrorPow he 0, hex⟩ X
    · exact ((hcX.chanList hq hn hc _).1 S).trans (mul_le_of_le_one_right hc (Real.sin_le_one _))
  have key : ∀ r : ℕ, hsN (chanList 2 0 Unit (mirrorPow W r) X) ≤ C * c ^ 2 * (twoCopyRate q n ^ 2) ^ 2 ^ r := by
    intro r
    have hg := (sineGain_mirrorPow hn (sineGain_of_isWindow hq hn hW)
      (sineGain_of_isWindow hq hn (isWindow_reverse hW)) r).1 c X hc hX hcX
    refine (hC _ (twoCopyRate q n ^ 2 ^ r * c) (fun k => ?_) fun S => ?_).trans (le_of_eq ?_)
    · obtain ⟨e, he, hex⟩ := exists_gate_of_isWindow hn hW k
      exact siteTw_regionCE_singleton_chanList 2 Unit _ ⟨e, mem_mirrorPow he r, hex⟩ X
    · exact (hg S).trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hμ _) hc) (Real.sin_le_one _))
    · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
      ring
  rw [← div_le_iff₀ hx]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlam : 0 < twoCopyRate q n ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  rw [div_le_iff₀ hx]
  refine hsN_chanList_le_of_mirrorPow 2 Unit (C := C * c ^ 2 / hsN X) hlam W X fun r => (key r).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg (twoCopyRate q n))
    (le_add_of_nonneg_right hε.le) (2 ^ r)) hC0
  refine h1.trans (le_of_eq ?_)
  field_simp

/-! ## The reference system -/

section Reference

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {k : ℕ}

/-- The part of a matrix on `k` copies with reference `R` for two fixed states of the reference. -/
def refPart (X : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) (r r' : R) :
    Matrix ((Fin k → ι) × Unit) ((Fin k → ι) × Unit) ℂ :=
  Matrix.of fun a b => X (a.1, r) (b.1, r')

/-- The average acts on every part separately. -/
theorem refPart_moment (ν : Measure (UG ι)) (X : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) (r r' : R) :
    refPart (moment ν k X) r r' = moment ν k (refPart X r r') := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [refPart, moment, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    Rqc.mul_kronecker_one_apply, Rqc.mul_kronecker_one_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Rqc.kronecker_one_mul_apply, Rqc.kronecker_one_mul_apply]
  rfl

omit [DecidableEq ι] [DecidableEq R] in
/-- The squared norm is the sum of the squared norms of the parts. -/
theorem sqNorm_eq_sum_refPart (X : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) :
    sqNorm X = ∑ r, ∑ r', sqNorm (refPart X r r') := by
  have h : ∀ {κ : Type} [Fintype κ] (Z : Matrix κ κ ℂ), sqNorm Z = ∑ i, ∑ j, ‖Z i j‖ ^ 2 := fun Z =>
    (hsN_eq_sum Z).trans Finset.sum_comm
  calc sqNorm X = ∑ a, ∑ r, ∑ b, ∑ r', ‖X (a, r) (b, r')‖ ^ 2 := by
        rw [h X, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Fintype.sum_prod_type _
    _ = ∑ r, ∑ a, ∑ b, ∑ r', ‖X (a, r) (b, r')‖ ^ 2 := Finset.sum_comm
    _ = ∑ r, ∑ r', ∑ a, ∑ b, ‖X (a, r) (b, r')‖ ^ 2 := Finset.sum_congr rfl fun r _ =>
        (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by
        rw [h, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Eq.trans ?_
          (Fintype.sum_unique fun u : Unit => ∑ y, ‖refPart X r r' (a, u) y‖ ^ 2).symm
        refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
        exact Finset.sum_congr rfl fun b _ =>
          (Fintype.sum_unique fun v : Unit => ‖refPart X r r' (a, default) (b, v)‖ ^ 2).symm

/-- **The reference does not matter**: a bound for the reference with one state gives the same bound for every
reference. -/
theorem sqNorm_moment_sub_le_of_unit {ν ν' : Measure (UG ι)} {C : ℝ}
    (h : ∀ X : Matrix ((Fin k → ι) × Unit) ((Fin k → ι) × Unit) ℂ, sqNorm (moment ν k X - moment ν' k X) ≤ C * sqNorm X)
    (X : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) : sqNorm (moment ν k X - moment ν' k X) ≤ C * sqNorm X := by
  rw [sqNorm_eq_sum_refPart, sqNorm_eq_sum_refPart X, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r' _ => ?_
  have e : refPart (moment ν k X - moment ν' k X) r r' =
      moment ν k (refPart X r r') - moment ν' k (refPart X r r') := by
    rw [← refPart_moment, ← refPart_moment]
    rfl
  rw [e]
  exact h _

end Reference

/-! ## The theorems -/

/-- **The gap for two copies of a product of different windows**: the proof of `TwoCopyWindowProductGap`. -/
theorem twoCopyWindowProductGap : TwoCopyWindowProductGap := by
  intro q n L T S hq hn hS R _ _ X
  rw [pow_mul]
  exact sqNorm_moment_sub_le_of_unit (sqNorm_moment_sub_le_of_windows (sq_nonneg (twoCopyRate q n))
    (fun hB _ hY => hsN_chanList_two_le hq hn hB hY) hS) X

/-- **The spectral gap for two copies of every circuit that connects all sites**: the proof of `TwoCopyWindowGap`. -/
theorem twoCopyWindowGap : TwoCopyWindowGap := by
  intro q n L S hq hn hS R _ _ X
  have h := twoCopyWindowProductGap q n L 1 S hq hn (hasWindows_one hS) R X
  rwa [mul_one] at h

end StrongKDesign

end
