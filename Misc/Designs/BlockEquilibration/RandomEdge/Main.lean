import Misc.Designs.BlockEquilibration.RandomEdge.Algebra
import Designs.Weak.Relative.SecondMoments.SignChain.GateSplit
import Misc.Designs.BlockEquilibration.RandomEdge.Labels
import Misc.Designs.BlockEquilibration.RandomEdgeStatement

/-!
# Theorem R: relative error of the i.i.d.-edge sign chain

Proof of `TheoremR` (`Misc/Designs/BlockEquilibration/RandomEdgeStatement.lean`) following
`Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`. The depth forms are in
`Misc/Designs/BlockEquilibration/RandomEdge/Depth.lean`.

The note runs a tilted Markov chain `Q` on signed partitions. Here the same argument is an
induction on `T` over all signed labellings `X` at once, applying the one-gate identity to the
*first* step: `P̄^{T+1} g_X = P̄^T (P̄ g_X)` and `P̄ g_X = ∑_e w_e P_e g_X` is a nonnegative combination
of `g_Y` whose `h`-weights sum to `h(X)` (`SLab.gate_split`, `SLab.h_split`). The claim
(`claim`) is, for `σ` in the sector `s` of `X` and `c` parts,
`(1 − (c−1) r^T) h(X) ≤ π(Ω_s) (P̄^T g_X)(σ) ≤ (1 + A_q((1 + a r^T)^{c−1} − 1)) h(X)`,
`r = 1 − κ`, `a = (q+1)/(q−1)`: the moment bound of Step 5 with its time-dependent base, unrolled
from the front.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- `U_T(c) = 1 + A_q((1 + a r^T)^{c−1} − 1)`. -/
def upperR (n : ℕ) (q cG : ℝ) (T c : ℕ) : ℝ :=
  1 + constA n q * ((1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (c - 1) - 1)

/-- `L_T(c) = 1 − (c−1) r^T`. -/
def lowerR (q cG : ℝ) (T c : ℕ) : ℝ := 1 - ((c : ℝ) - 1) * (1 - kappaR q cG) ^ T

/-- `π(Ω_s) (P̄^T g_X)(σ)`. -/
def phiR (q : ℝ) (w : Gate n → ℝ) (T : ℕ) (X : SLab n) (σ : Config n) : ℝ :=
  sectorMass n q X.sgn * ((avgKernel q w ^ T).mulVec X.g) σ

/-- The joining weight `∑_e w_e [e joins two parts]`. -/
def joinW (w : Gate n → ℝ) (X : SLab n) : ℝ := ∑ e, if X.l e.fst = X.l e.snd then 0 else w e

theorem kappaR_nonneg {q cG : ℝ} (hcG : 0 ≤ cG) : 0 ≤ kappaR q cG := by
  unfold kappaR pPrime
  positivity

theorem kappaR_le_one {q cG : ℝ} (hq : 1 < q) (hcG : 0 ≤ cG) (hc1 : cG ≤ 1) : kappaR q cG ≤ 1 := by
  unfold kappaR
  have := pPrime_le_one hq
  have : 0 ≤ pPrime q := by unfold pPrime; positivity
  nlinarith

/-- `P̄^{T+1} g = ∑_e w_e P̄^T (P_e g)`. -/
theorem avg_pow_succ_mulVec (q : ℝ) (w : Gate n → ℝ) (T : ℕ) (f : Config n → ℝ) :
    (avgKernel q w ^ (T + 1)).mulVec f =
      ∑ e, w e • (avgKernel q w ^ T).mulVec ((gateKernel q e).mulVec f) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec, avgKernel, Matrix.sum_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- The value of one edge, `π(Ω_s) (P̄^T P_e g_X)(σ)`, through the one-gate identity. -/
theorem edge_value_split {q : ℝ} (hq : 1 < q) (w : Gate n → ℝ) (T : ℕ) (X : SLab n) (e : Gate n)
    (hab : X.l e.fst ≠ X.l e.snd) (σ : Config n) :
    sectorMass n q X.sgn * ((avgKernel q w ^ T).mulVec ((gateKernel q e).mulVec X.g)) σ =
      (1 - eta q) / 2 * phiR q w T (X.merge (X.l e.fst) (X.l e.snd)) σ +
        eta q / 2 * phiR q w T (X.move e.fst (X.l e.snd)) σ +
        eta q / 2 * phiR q w T (X.move e.snd (X.l e.fst)) σ := by
  have hfun : (gateKernel q e).mulVec X.g =
      ((1 - eta q) / 2) • (X.merge (X.l e.fst) (X.l e.snd)).g +
        (eta q / 2) • (X.move e.fst (X.l e.snd)).g + (eta q / 2) • (X.move e.snd (X.l e.fst)).g := by
    rw [SLab.gate_split hq X e hab]
    funext x
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [phiR, SLab.sgn_merge X hab, SLab.sgn_move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem upperR_mono {q cG : ℝ} (hq : 1 < q) (_hcG : 0 ≤ cG) (hκ : kappaR q cG ≤ 1) (T : ℕ)
    {c c' : ℕ} (h : c' ≤ c) : upperR n q cG T c' ≤ upperR n q cG T c := by
  unfold upperR
  have hA := (constA_pos hq n).le
  have hr : 0 ≤ 1 - kappaR q cG := by linarith
  have hab : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
  have hb : 1 ≤ 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T := by
    have := mul_nonneg hab (pow_nonneg hr T)
    linarith
  have := pow_le_pow_right₀ hb (Nat.sub_le_sub_right h 1)
  nlinarith

theorem lowerR_anti {q cG : ℝ} (hκ : kappaR q cG ≤ 1) (T : ℕ) {c c' : ℕ} (h : c' ≤ c) :
    lowerR q cG T c ≤ lowerR q cG T c' := by
  unfold lowerR
  have hr : 0 ≤ (1 - kappaR q cG) ^ T := pow_nonneg (by linarith) T
  have : (c' : ℝ) ≤ c := by exact_mod_cast h
  nlinarith

/-- `κ (c − 1) ≤ p' · (joining weight)`. -/
theorem kappa_parts_le {q cG : ℝ} (hq : 1 < q) (hn : 2 ≤ n) {w : Gate n → ℝ} (hw : IsCutBound w cG)
    (X : SLab n) : kappaR q cG * ((X.parts : ℝ) - 1) ≤ pPrime q * joinW w X := by
  have hp : 0 ≤ pPrime q := by unfold pPrime; positivity
  have hJ : 0 ≤ joinW w X := Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact le_rfl
    · exact hw.1 e
  have h1 := X.one_le_parts (by omega)
  have hκ := kappaR_nonneg (q := q) hw.2.2.1
  rcases Nat.lt_or_ge X.parts 2 with h2 | h2
  · have : X.parts = 1 := by omega
    rw [this]
    simp only [Nat.cast_one, sub_self, mul_zero]
    exact mul_nonneg hp hJ
  · have hc := X.parts_mul_cut_le hw h2
    unfold kappaR
    have hcG := hw.2.2.1
    have : (X.parts : ℝ) * cG ≤ 2 * joinW w X := hc
    nlinarith

/-- The hypothesis of the induction at time `T`. -/
def ClaimAt (q cG : ℝ) (w : Gate n → ℝ) (T : ℕ) : Prop :=
  ∀ (X : SLab n) (σ : Config n), parity σ = X.sgn →
    lowerR q cG T X.parts * X.h q ≤ phiR q w T X σ ∧
      phiR q w T X σ ≤ upperR n q cG T X.parts * X.h q

/-- One edge of the induction step: the two bounds for `π(Ω_s) (P̄^T P_e g_X)(σ)`. -/
theorem edge_bounds {q cG : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {w : Gate n → ℝ} (hw : IsCutBound w cG)
    {T : ℕ} (ih : ClaimAt q cG w T) (X : SLab n) (σ : Config n) (hσ : parity σ = X.sgn)
    (e : Gate n) :
    lowerR q cG T X.parts * X.h q +
        (if X.l e.fst = X.l e.snd then 0 else 1) * ((1 - kappaR q cG) ^ T * pPrime q * X.h q) ≤
      sectorMass n q X.sgn * ((avgKernel q w ^ T).mulVec ((gateKernel q e).mulVec X.g)) σ ∧
    sectorMass n q X.sgn * ((avgKernel q w ^ T).mulVec ((gateKernel q e).mulVec X.g)) σ ≤
      upperR n q cG T X.parts * X.h q - (if X.l e.fst = X.l e.snd then 0 else 1) *
        ((upperR n q cG T X.parts - upperR n q cG T (X.parts - 1)) * pPrime q * X.h q) := by
  have hcG := hw.2.2.1
  have hκ1 := kappaR_le_one hq hcG (SLab.cut_le_one hw hn)
  have hη0 := zero_lt_eta hq
  have hη1 := eta_lt_one' hq
  by_cases hab : X.l e.fst = X.l e.snd
  · simp only [hab, ite_true, zero_mul, add_zero, sub_zero]
    rw [SLab.gate_same hq X e hab]
    exact ih X σ hσ
  simp only [hab, ite_false, one_mul]
  rw [edge_value_split hq w T X e hab σ]
  have hc1 := X.one_le_parts (by omega)
  have hM := ih _ σ (by rw [SLab.sgn_merge X hab]; exact hσ)
  have hi := ih (X.move e.fst (X.l e.snd)) σ hσ
  have hj := ih (X.move e.snd (X.l e.fst)) σ hσ
  have hMp : (X.merge (X.l e.fst) (X.l e.snd)).parts = X.parts - 1 := by
    have := X.parts_merge e hab
    omega
  rw [hMp] at hM
  have hL' : lowerR q cG T (X.parts - 1) = lowerR q cG T X.parts + (1 - kappaR q cG) ^ T := by
    simp only [lowerR]
    rw [Nat.cast_sub hc1, Nat.cast_one]
    ring
  rw [hL'] at hM
  have hsplit := SLab.h_split hq X e hab
  have hmerge := SLab.h_merge_ge hq X e hab
  have hhM := (X.merge (X.l e.fst) (X.l e.snd)).h_nonneg hq
  have hhi := (X.move e.fst (X.l e.snd)).h_nonneg hq
  have hhj := (X.move e.snd (X.l e.fst)).h_nonneg hq
  have hUi := upperR_mono (n := n) hq hcG hκ1 T (X.parts_move e.fst e.snd)
  have hUj := upperR_mono (n := n) hq hcG hκ1 T (X.parts_move e.snd e.fst)
  have hLi := lowerR_anti (q := q) (cG := cG) hκ1 T (X.parts_move e.fst e.snd)
  have hLj := lowerR_anti (q := q) (cG := cG) hκ1 T (X.parts_move e.snd e.fst)
  have hUU : upperR n q cG T (X.parts - 1) ≤ upperR n q cG T X.parts :=
    upperR_mono hq hcG hκ1 T (Nat.sub_le _ 1)
  have hr0 : 0 ≤ (1 - kappaR q cG) ^ T := pow_nonneg (by linarith) T
  have ha : 0 ≤ (1 - eta q) / 2 := by linarith
  have hb : 0 ≤ eta q / 2 := by linarith
  generalize phiR q w T (X.merge (X.l e.fst) (X.l e.snd)) σ = PM at *
  generalize phiR q w T (X.move e.fst (X.l e.snd)) σ = Pi at *
  generalize phiR q w T (X.move e.snd (X.l e.fst)) σ = Pj at *
  generalize (X.merge (X.l e.fst) (X.l e.snd)).h q = hM' at *
  generalize (X.move e.fst (X.l e.snd)).h q = hi' at *
  generalize (X.move e.snd (X.l e.fst)).h q = hj' at *
  generalize upperR n q cG T (X.move e.fst (X.l e.snd)).parts = Ui at *
  generalize upperR n q cG T (X.move e.snd (X.l e.fst)).parts = Uj at *
  generalize lowerR q cG T (X.move e.fst (X.l e.snd)).parts = Li at *
  generalize lowerR q cG T (X.move e.snd (X.l e.fst)).parts = Lj at *
  generalize upperR n q cG T X.parts = U at *
  generalize upperR n q cG T (X.parts - 1) = U' at *
  generalize lowerR q cG T X.parts = L at *
  generalize (1 - kappaR q cG) ^ T = r at *
  generalize X.h q = H at *
  generalize eta q = η at *
  constructor
  · have e1 := mul_le_mul_of_nonneg_left hM.1 ha
    have e2 := mul_le_mul_of_nonneg_left hi.1 hb
    have e3 := mul_le_mul_of_nonneg_left hj.1 hb
    have e2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLi hhi) hb
    have e3' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLj hhj) hb
    have e4 := mul_le_mul_of_nonneg_left hmerge hr0
    have e5 := congrArg (fun z => L * z) hsplit
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hM.2 ha
    have e2 := mul_le_mul_of_nonneg_left hi.2 hb
    have e3 := mul_le_mul_of_nonneg_left hj.2 hb
    have e2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUi hhi) hb
    have e3' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUj hhj) hb
    have e4 := mul_le_mul_of_nonneg_left hmerge (sub_nonneg.2 hUU)
    have e5 := congrArg (fun z => U * z) hsplit
    linarith

/-- The case `T = 0`. -/
theorem claim_zero {q cG : ℝ} (hn : 2 ≤ n) (hq : 1 < q) (w : Gate n → ℝ) : ClaimAt q cG w 0 := by
  intro X σ hσ
  have hphi : phiR q w 0 X σ = sectorMass n q X.sgn * X.g σ := by
    simp [phiR, Matrix.one_mulVec]
  rw [hphi]
  have h1 := X.one_le_parts (by omega)
  rcases Nat.lt_or_ge X.parts 2 with h2 | h2
  · have hc : X.parts = 1 := by omega
    rw [SLab.base_one hq X hc σ hσ, hc]
    simp [lowerR, upperR]
  have hh := X.h_nonneg hq
  have hg := X.g_nonneg σ
  have hS0 : 0 ≤ sectorMass n q X.sgn := Finset.sum_nonneg fun y _ => (piWeight_pos hq y).le
  have hS1 : sectorMass n q X.sgn ≤ (1 + q⁻¹ ^ n) / 2 := by
    rw [SLab.sectorMass_eq hq X.sgn_cases]
    have : 0 ≤ q⁻¹ ^ n := by positivity
    rcases X.sgn_cases with h | h <;> rw [h] <;> linarith
  constructor
  · have : lowerR q cG 0 X.parts ≤ 0 := by
      unfold lowerR
      have : (2 : ℝ) ≤ X.parts := by exact_mod_cast h2
      simp only [pow_zero, mul_one]
      linarith
    have := mul_nonneg hS0 hg
    nlinarith
  have hC : 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ 0 = 2 * q / (q - 1) := by
    have : q - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hbase := base_const_le hq n (x := X.parts - 1) (by omega)
  have hx : X.parts - 1 + 1 = X.parts := by omega
  rw [hx] at hbase
  have hgle := X.g_le_pow_mul_h hq σ
  have hA := (constA_pos hq n).le
  have hCx : 1 ≤ (2 * q / (q - 1)) ^ (X.parts - 1) :=
    one_le_pow₀ ((le_div_iff₀ (by linarith)).2 (by linarith))
  unfold upperR
  rw [hC]
  calc sectorMass n q X.sgn * X.g σ
      ≤ (1 + q⁻¹ ^ n) / 2 * ((2 * q / (q - 1)) ^ X.parts * X.h q) :=
        mul_le_mul hS1 hgle hg (by positivity)
    _ = (1 + q⁻¹ ^ n) / 2 * (2 * q / (q - 1)) ^ X.parts * X.h q := by ring
    _ ≤ constA n q * ((2 * q / (q - 1)) ^ (X.parts - 1) - 1) * X.h q :=
        mul_le_mul_of_nonneg_right hbase hh
    _ ≤ (1 + constA n q * ((2 * q / (q - 1)) ^ (X.parts - 1) - 1)) * X.h q := by nlinarith

/-- The induction step. -/
theorem claim_succ {q cG : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {w : Gate n → ℝ} (hw : IsCutBound w cG)
    {T : ℕ} (ih : ClaimAt q cG w T) : ClaimAt q cG w (T + 1) := by
  intro X σ hσ
  have hcG := hw.2.2.1
  have hκ0 := kappaR_nonneg (q := q) hcG
  have hκ1 := kappaR_le_one hq hcG (SLab.cut_le_one hw hn)
  have hA := (constA_pos hq n).le
  have hh := X.h_nonneg hq
  have hc1 := X.one_le_parts (by omega)
  have hr0 : 0 ≤ (1 - kappaR q cG) ^ T := pow_nonneg (by linarith) T
  have hphi : phiR q w (T + 1) X σ = ∑ e, w e *
      (sectorMass n q X.sgn * ((avgKernel q w ^ T).mulVec ((gateKernel q e).mulVec X.g)) σ) := by
    simp only [phiR, avg_pow_succ_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hJ : ∀ y : ℝ, ∑ e, w e * ((if X.l e.fst = X.l e.snd then 0 else 1) * y) = joinW w X * y := by
    intro y
    unfold joinW
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hsumw : ∀ y : ℝ, ∑ e : Gate n, w e * y = y := fun y => by
    rw [← Finset.sum_mul, hw.2.1, one_mul]
  have hkp := kappa_parts_le hq hn hw X
  rw [hphi]
  constructor
  · have hs := Finset.sum_le_sum (s := univ) (fun e _ =>
      mul_le_mul_of_nonneg_left (edge_bounds hn hq hw ih X σ hσ e).1 (hw.1 e))
    simp only [mul_add, Finset.sum_add_distrib, hsumw, hJ] at hs
    refine le_trans ?_ hs
    have hgoal : lowerR q cG (T + 1) X.parts =
        lowerR q cG T X.parts + kappaR q cG * ((X.parts : ℝ) - 1) * (1 - kappaR q cG) ^ T := by
      simp only [lowerR, pow_succ]
      ring
    rw [hgoal]
    have := mul_le_mul_of_nonneg_right hkp (mul_nonneg hr0 hh)
    nlinarith
  · have hs := Finset.sum_le_sum (s := univ) (fun e _ =>
      mul_le_mul_of_nonneg_left (edge_bounds hn hq hw ih X σ hσ e).2 (hw.1 e))
    simp only [mul_sub, Finset.sum_sub_distrib, hsumw, hJ] at hs
    refine le_trans hs ?_
    have hab : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
    have hb1 : 1 ≤ 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T := by
      have := mul_nonneg hab hr0
      linarith
    have hbern := bernoulli_step hb1 hκ0 hκ1 (X.parts - 1)
    rw [Nat.cast_sub hc1, Nat.cast_one] at hbern
    have hstep : 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ (T + 1) =
        (1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) -
          kappaR q cG * ((1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) - 1) := by
      rw [pow_succ]
      ring
    have hDn : 0 ≤ (1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (X.parts - 1) -
        (1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (X.parts - 1 - 1) :=
      sub_nonneg.2 (pow_le_pow_right₀ hb1 (Nat.sub_le _ _))
    simp only [upperR]
    rw [hstep]
    generalize 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T = b at *
    generalize b ^ (X.parts - 1) = B at *
    generalize b ^ (X.parts - 1 - 1) = B' at *
    generalize (b - kappaR q cG * (b - 1)) ^ (X.parts - 1) = B'' at *
    have P1 := mul_le_mul_of_nonneg_left hkp (mul_nonneg (mul_nonneg hA hDn) hh)
    have P2 := mul_le_mul_of_nonneg_left hbern (mul_nonneg hA hh)
    nlinarith

theorem claim {q cG : ℝ} (hn : 2 ≤ n) (hq : 1 < q) {w : Gate n → ℝ} (hw : IsCutBound w cG)
    (T : ℕ) : ClaimAt q cG w T := by
  induction T with
  | zero => exact claim_zero hn hq w
  | succ T ih => exact claim_succ hn hq hw ih

/-- Theorem R. -/
theorem theoremR : TheoremR := by
  intro n q w cG hn hq hw T σ τ hστ
  have hcl := claim hn hq hw T (SLab.init τ) σ (by rw [SLab.init_sgn]; exact hστ)
  rw [SLab.init_parts, SLab.init_h] at hcl
  have hmv : ((avgKernel q w ^ T).mulVec (SLab.init τ).g) σ = 2 ^ n * (avgKernel q w ^ T) σ τ := by
    simp only [Matrix.mulVec, dotProduct, SLab.init_g]
    rw [Finset.sum_eq_single τ (fun y _ hy => by simp [hy]) (by simp)]
    simp only [ite_true]
    ring
  have hphi : phiR q w T (SLab.init τ) σ =
      sectorMass n q (parity τ) * (2 ^ n * (avgKernel q w ^ T) σ τ) := by
    rw [phiR, hmv, SLab.init_sgn]
  rw [hphi] at hcl
  have hπ := piWeight_pos hq τ
  have hS : 0 < sectorMass n q (parity τ) :=
    Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hratio : (avgKernel q w ^ T) σ τ / sectorWeight q τ =
      (sectorMass n q (parity τ) * (2 ^ n * (avgKernel q w ^ T) σ τ)) / (2 ^ n * piWeight q τ) := by
    rw [sectorWeight_eq, div_div_eq_mul_div]
    rw [mul_left_comm, mul_div_mul_left _ _ h2.ne', mul_comm]
  have hden : 0 < 2 ^ n * piWeight q τ := by positivity
  rw [hratio, le_div_iff₀ hden, div_le_iff₀ hden]
  refine ⟨?_, le_trans hcl.2 ?_⟩
  · exact hcl.1
  · apply mul_le_mul_of_nonneg_right _ hden.le
    simp only [upperR, deltaR]
    have hA := (constA_pos hq n).le
    have hab : 0 ≤ (q + 1) / (q - 1) := div_nonneg (by linarith) (by linarith)
    have hcG := hw.2.2.1
    have hκ1 := kappaR_le_one hq hcG (SLab.cut_le_one hw hn)
    have hexp : (1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (n - 1) ≤
        Real.exp (((n : ℝ) - 1) * ((q + 1) / (q - 1)) * (1 - kappaR q cG) ^ T) := by
      have hy : 0 ≤ 1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T := by
        have := mul_nonneg hab (pow_nonneg (by linarith : (0:ℝ) ≤ 1 - kappaR q cG) T)
        linarith
      calc (1 + (q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (n - 1)
          ≤ Real.exp ((q + 1) / (q - 1) * (1 - kappaR q cG) ^ T) ^ (n - 1) := by
            gcongr
            linarith [Real.add_one_le_exp ((q + 1) / (q - 1) * (1 - kappaR q cG) ^ T)]
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * ((q + 1) / (q - 1) * (1 - kappaR q cG) ^ T)) := by
            rw [← Real.exp_nat_mul]
        _ = _ := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            ring_nf
    nlinarith

end BlockEquilibration
