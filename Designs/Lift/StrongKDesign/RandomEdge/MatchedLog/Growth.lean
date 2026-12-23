import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.Window.Bell
import StrongKDesign.Tools.BellDefect.DefectStep

/-!
# Growth of Bell weights under random edges

`σ` is a state of the sector `(r + 1, r' + 1)` whose pair weights satisfy `re tr(Ω_{ij,A} σ) ≤ C₀ κ^|A|` for every set
`A` of sites, with `κ < 1`. Gates are Haar on a uniformly random edge of a connected `c`-edge-connected graph `G` with
`E = reE G` edges, and `Φ = Σ_e w_e E_e` is the averaged one-gate channel. A gate on an edge that does not cross the
boundary of `A` fixes `Ω_A`; a crossing gate replaces it by `(q² + 1)⁻¹ Ω_{A∖x} + q²(q² + 1)⁻¹ Ω_{A∪y}`, which preserves
`u_A = q^(-2|A|)` and multiplies `q^(-|A|)` by `2q/(q² + 1) < 1`. At least `rcSigma c` edges cross.

## Main results

* `re_trace_latPair_avgGateCEw_le`: one step for a bound of the form `u_A + C + D / q^|A|`;
* `re_trace_latPair_univ_annChanW`: the weight of the pair projector on all sites is conserved;
* **`latPair_annChanW_growth`**: for `K ≤ n`, after `T` gates
  `re tr(Ω_A Φ^T σ) ≤ u_A + C₀ κ^K + q^K (1 − (1 − 2q/(q² + 1)) rcSigma c / E)^T / q^|A|`;
* **`bellK_annChanW_le_of_weight`**: `re tr(K_A Φ^T σ) ≤ 3 u_A` for `|A| ≤ ℓ`, once `C₀ κ^K ≤ q^(-2ℓ)` and
  `T ≥ (E / rcSigma c) (K + 2ℓ) log q / (1 − 2q/(q² + 1))`;
* `bellK_annChanW_cap_of_weight`: the same for all later times, in the form of the hypothesis `hcap` of
  `qsec_decay_of_family_cap` for the state `Φ^{T₀} σ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## Elementary facts -/

/-- `0 < 1 − 2q/(q² + 1)` for `q ≥ 2`. -/
theorem growth_gap_pos (hq : 2 ≤ q) : 0 < 1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith

/-- `1 − 2q/(q² + 1) ≤ 1`. -/
theorem growth_gap_le_one (q : ℕ) : 1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  have : 0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  linarith

/-- `rcSigma c / E ≤ 1` on a connected `c`-edge-connected graph with at least two sites. -/
theorem rcSigma_div_reE_le_one {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c) : rcSigma c / (reE G : ℝ) ≤ 1 := by
  have h1 := rcSigma_le_card_bd hconn hc ({⟨0, by omega⟩} : Finset (Fin n)) (by simp) (by simp; omega)
  have h2 : ((SetChain.bd G ({⟨0, by omega⟩} : Finset (Fin n))).card : ℝ) ≤ (reE G : ℝ) := by
    rw [reE_eq_card_edgeFinset]
    exact_mod_cast SetChain.card_bd_le G _
  exact div_le_one_of_le₀ (h1.trans h2) (Nat.cast_nonneg _)

/-- The weight of a pair projector in a state is at most `1`. -/
theorem re_trace_latPair_le_one (hq : 1 ≤ q) {σ : LatM} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) : (latPair α A i j * σ).trace.re ≤ 1 := by
  have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair α hq A i j) hσ.1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ.2] at h
  linarith

/-- `re tr(X Φσ) = Σ_e w_e re tr(X E_e σ)`. -/
theorem re_trace_mul_avgGateCEw (w : Edge n → ℝ) (X σ : LatM) :
    (X * avgGateCEw (r + 1) (r' + 1) α w σ).trace.re =
      ∑ e, w e * (X * gateCE (r + 1) (r' + 1) α e σ).trace.re := by
  rw [avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-! ## One gate -/

/-- One gate that does not cross the boundary of `A` keeps the weight of `Ω_A`. -/
theorem re_trace_latPair_gateCE_of_not_cross (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (h : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) (σ : LatM) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α A i j * gateCE (r + 1) (r' + 1) α e σ).trace.re = (latPair α A i j * σ).trace.re := by
  rw [← (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).trace_mul]
  rcases h with h | h
  · rw [gateCE_latPair_of_subset α hq e h.1 h.2]
  · rw [gateCE_latPair_of_not_mem α (by omega) e h.1 h.2]

/-- Arithmetic of a crossing gate: with `a = |A|`, the combination of the bounds at `A∖x` and `A∪y` is
`u_A + C + (2q/(q² + 1)) D / q^a`. -/
theorem growth_cross_arith (hq : 2 ≤ q) {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) (C D : ℝ) :
    ((q : ℝ) ^ 2 + 1)⁻¹ * (bellU q (A.erase x) + C + D / (q : ℝ) ^ (A.erase x).card) +
      (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (bellU q (insert y A) + C + D / (q : ℝ) ^ (insert y A).card) =
    bellU q A + C + 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * D / (q : ℝ) ^ A.card := by
  have hu := bellU_cross_real (by omega : 1 ≤ q) hx hy
  have hA : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
  have hI : (insert y A).card = (A.erase x).card + 2 := by
    rw [Finset.card_insert_of_notMem hy, hA]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hC : ((q : ℝ) ^ 2 + 1)⁻¹ * C + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * C = C := by
    field_simp
    ring
  have hD : ((q : ℝ) ^ 2 + 1)⁻¹ * (D / (q : ℝ) ^ (A.erase x).card) +
      (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (D / (q : ℝ) ^ (insert y A).card) =
      2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * D / (q : ℝ) ^ A.card := by
    rw [hI, hA]
    field_simp
    ring
  linear_combination hu + hC + hD

/-- One gate on a crossing edge: a bound `u_B + C + D / q^|B|` for all `B` improves at `A` to
`u_A + C + (2q/(q² + 1)) D / q^|A|`. -/
theorem re_trace_latPair_gateCE_cross_le (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (h : (e.1.1 ∈ A ∧ e.1.2 ∉ A) ∨ (e.1.2 ∈ A ∧ e.1.1 ∉ A)) {σ : LatM} {C D : ℝ} (i : Fin (r + 1))
    (j : Fin (r' + 1))
    (hf : ∀ B : Finset (Fin n), (latPair α B i j * σ).trace.re ≤ bellU q B + C + D / (q : ℝ) ^ B.card) :
    (latPair α A i j * gateCE (r + 1) (r' + 1) α e σ).trace.re ≤
      bellU q A + C + 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * D / (q : ℝ) ^ A.card := by
  have e1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  have hc₁ : 0 ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hc₂ : 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  rw [← (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).trace_mul]
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [gateCE_latPair_cross α hq e hx hy, e1, e2, win_re_trace_combo, ← growth_cross_arith hq hx hy C D]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _) hc₁) (mul_le_mul_of_nonneg_left (hf _) hc₂)
  · rw [gateCE_latPair_cross' α hq e hy hx, e1, e2, win_re_trace_combo, ← growth_cross_arith hq hy hx C D]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _) hc₁) (mul_le_mul_of_nonneg_left (hf _) hc₂)

/-! ## One step of the averaged channel -/

/-- **One step.** If `re tr(Ω_B σ) ≤ u_B + C + D / q^|B|` for all `B`, then after one gate on a random edge the bound at
`A` holds with `D` multiplied by `1 − (1 − 2q/(q² + 1)) |∂A| / E`. -/
theorem re_trace_latPair_avgGateCEw_le (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < reE G) {σ : LatM} {C D : ℝ} (i : Fin (r + 1)) (j : Fin (r' + 1))
    (hf : ∀ B : Finset (Fin n), (latPair α B i j * σ).trace.re ≤ bellU q B + C + D / (q : ℝ) ^ B.card)
    (A : Finset (Fin n)) :
    (latPair α A i j * avgGateCEw (r + 1) (r' + 1) α (reW G) σ).trace.re ≤
      bellU q A + C + (1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) *
        (((SetChain.bd G A).card : ℝ) / (reE G : ℝ))) * D / (q : ℝ) ^ A.card := by
  set X : ℝ := bellU q A + C + D / (q : ℝ) ^ A.card with hX
  set Y : ℝ := bellU q A + C + 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * D / (q : ℝ) ^ A.card with hY
  have hw : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hedge : ∀ e : Edge n, reW G e * (latPair α A i j * gateCE (r + 1) (r' + 1) α e σ).trace.re ≤
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then X else 0) +
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then Y - X else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then Y - X else 0)) := by
    intro e
    by_cases hadj : G.Adj e.1.1 e.1.2
    swap
    · simp [reW, hadj]
    have h0 : reW G e = 1 / (2 * (reE G : ℝ)) := by simp [reW, hadj]
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
    · have h := re_trace_latPair_gateCE_of_not_cross hq e (Or.inl ⟨h1, h2⟩) σ i j
      simpa [hadj, h1, h2, h] using hf A
    · have h := re_trace_latPair_gateCE_cross_le hq e (Or.inl ⟨h1, h2⟩) i j hf
      simpa [hadj, h1, h2] using h
    · have h := re_trace_latPair_gateCE_cross_le hq e (Or.inr ⟨h2, h1⟩) i j hf
      simpa [hadj, h1, h2] using h
    · have h := re_trace_latPair_gateCE_of_not_cross hq e (Or.inr ⟨h1, h2⟩) σ i j
      simpa [hadj, h1, h2, h] using hf A
  rw [re_trace_mul_avgGateCEw]
  refine (Finset.sum_le_sum fun e _ => hedge e).trans (le_of_eq ?_)
  rw [sum_edge_bound G A X (fun _ => Y), Finset.sum_const, nsmul_eq_mul, hX, hY]
  field_simp
  ring

/-- The weight of the pair projector on all sites is conserved by the averaged channel. -/
theorem re_trace_latPair_univ_annChanW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) (T : ℕ) (σ : LatM)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α Finset.univ i j * annChanW (r + 1) (r' + 1) α w T σ).trace.re =
      (latPair α Finset.univ i j * σ).trace.re := by
  induction T with
  | zero => rw [annChanW_zero]
  | succ T ih =>
    rw [annChanW_succ, re_trace_mul_avgGateCEw]
    simp only [re_trace_latPair_gateCE_of_not_cross hq _
      (Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
    rw [← Finset.sum_mul, hw1, one_mul, ih]

/-! ## The growth lemma -/

/-- **Growth of Bell weights.** If `re tr(Ω_{ij,A} σ) ≤ C₀ κ^|A|` for all `A`, then after `T` gates on uniformly random
edges of a connected `c`-edge-connected graph, for every `K ≤ n` and every `A`,
`re tr(Ω_{ij,A} Φ^T σ) ≤ u_A + C₀ κ^K + q^K (1 − (1 − 2q/(q² + 1)) rcSigma c / E)^T / q^|A|`. -/
theorem latPair_annChanW_growth (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {C₀ κ : ℝ} (hC : 0 ≤ C₀) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {σ : LatM} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (h : ∀ A : Finset (Fin n), (latPair α A i j * σ).trace.re ≤ C₀ * κ ^ A.card) {K : ℕ} (hK : K ≤ n) (T : ℕ)
    (A : Finset (Fin n)) :
    (latPair α A i j * annChanW (r + 1) (r' + 1) α (reW G) T σ).trace.re ≤
      bellU q A + C₀ * κ ^ K +
        (q : ℝ) ^ K * (1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * (rcSigma c / (reE G : ℝ))) ^ T /
          (q : ℝ) ^ A.card := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hE : 0 < reE G := reE_pos hn hconn
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  have hgap := growth_gap_pos hq
  have hgap1 := growth_gap_le_one q
  have hρ1 := rcSigma_div_reE_le_one hn hconn hc
  have hρ0 : 0 ≤ rcSigma c / (reE G : ℝ) := div_nonneg (rcSigma_pos c).le hEpos.le
  set lam : ℝ := 1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * (rcSigma c / (reE G : ℝ)) with hlam
  have hlam0 : 0 ≤ lam := by
    have := (mul_le_of_le_one_right hgap.le hρ1).trans hgap1
    linarith
  have hCK : 0 ≤ C₀ * κ ^ K := by positivity
  induction T generalizing A with
  | zero =>
    rw [annChanW_zero, pow_zero, mul_one]
    have hu := bellU_nonneg (q := q) A
    by_cases hA : K ≤ A.card
    · have h1 : C₀ * κ ^ A.card ≤ C₀ * κ ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ0 hκ1 hA) hC
      have h2 : 0 ≤ (q : ℝ) ^ K / (q : ℝ) ^ A.card := by positivity
      linarith [h A]
    · have h1 : 1 ≤ (q : ℝ) ^ K / (q : ℝ) ^ A.card := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ hq1 (by omega)
      linarith [re_trace_latPair_le_one (by omega : 1 ≤ q) hσ A i j]
  | succ T ih =>
    have hD : ∀ m : ℕ, 0 ≤ (q : ℝ) ^ K * lam ^ m / (q : ℝ) ^ A.card := fun m => by positivity
    have hu := bellU_nonneg (q := q) A
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have h1 := re_trace_latPair_le_one (by omega : 1 ≤ q)
        (mem_stateSet_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) hw1 (T + 1) hσ) ∅ i j
      have h2 : bellU q (∅ : Finset (Fin n)) = 1 := by simp [bellU]
      linarith [hD (T + 1)]
    · by_cases hun : A = Finset.univ
      · subst hun
        rw [re_trace_latPair_univ_annChanW hq hw1]
        have h1 : C₀ * κ ^ (Finset.univ : Finset (Fin n)).card ≤ C₀ * κ ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ0 hκ1 (by simpa using hK)) hC
        linarith [h Finset.univ, hD (T + 1)]
      · have hlt : A.card < n := by
          have := (Finset.card_lt_iff_ne_univ A).2 hun
          simpa using this
        have hstep := re_trace_latPair_avgGateCEw_le hq G hE i j ih A
        rw [← annChanW_succ] at hstep
        have hbd := div_le_div_of_nonneg_right
          (rcSigma_le_card_bd hconn hc A (Finset.card_pos.2 hne) hlt) hEpos.le
        have hfac : 1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) *
            (((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) ≤ lam := by
          have := mul_le_mul_of_nonneg_left hbd hgap.le
          linarith
        have h3 := mul_le_mul_of_nonneg_right hfac (hD T)
        have e1 : lam * ((q : ℝ) ^ K * lam ^ T / (q : ℝ) ^ A.card) =
            (q : ℝ) ^ K * lam ^ (T + 1) / (q : ℝ) ^ A.card := by ring
        rw [e1, ← mul_div_assoc] at h3
        linarith

/-! ## The cap on the Bell defect -/

/-- If every pair weight at `A` is at most `B`, so is the weight of the Bell defect `K_A`. -/
theorem re_trace_bellK_le_of_latPair {σ : LatM} {A : Finset (Fin n)} {B : ℝ}
    (h : ∀ i j, (latPair α A i j * σ).trace.re ≤ B) : (bellK α A * σ).trace.re ≤ B := by
  have hN : (0 : ℝ) < (((r + 1) * (r' + 1) : ℕ) : ℝ) := by positivity
  have hc : ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = (((((r + 1) * (r' + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hs : ∑ i, ∑ j, (latPair α A i j * σ).trace.re ≤ (((r + 1) * (r' + 1) : ℕ) : ℝ) * B := by
    calc _ ≤ ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp [mul_assoc]
  rw [bellK, hc, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [inv_mul_le_iff₀ hN]
  exact hs

/-- The number of gates in `bellK_annChanW_le_of_weight` makes the transient at most `q^(-2ℓ)`. -/
theorem growth_transient_le (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {K ℓ T : ℕ}
    (hT : 1 / ρ * ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q / (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ≤ T) :
    (q : ℝ) ^ K * (1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * ρ) ^ T ≤ 1 / (q : ℝ) ^ (2 * ℓ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hgap := growth_gap_pos hq
  have hgap1 := growth_gap_le_one q
  set g : ℝ := 1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) with hg
  have h0 : 0 ≤ 1 - g * ρ := by
    have := (mul_le_of_le_one_right hgap.le hρ1).trans hgap1
    linarith
  have h1 : (1 - g * ρ) ^ T ≤ Real.exp (-(g * ρ * T)) := by
    calc (1 - g * ρ) ^ T ≤ Real.exp (-(g * ρ)) ^ T := pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) T
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q ≤ g * ρ * T := by
    have h3 := mul_le_mul_of_nonneg_left hT (mul_pos hgap hρ0).le
    have e : g * ρ * (1 / ρ * ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q / g) = ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q := by
      field_simp
    linarith
  have h4 : Real.exp (-(g * ρ * T)) ≤ 1 / (q : ℝ) ^ (K + 2 * ℓ) := by
    have e : 1 / (q : ℝ) ^ (K + 2 * ℓ) = Real.exp (-(((K + 2 * ℓ : ℕ) : ℝ) * Real.log q)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0, one_div]
    rw [e]
    exact Real.exp_le_exp.2 (by linarith)
  calc (q : ℝ) ^ K * (1 - g * ρ) ^ T ≤ (q : ℝ) ^ K * (1 / (q : ℝ) ^ (K + 2 * ℓ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity)
    _ = 1 / (q : ℝ) ^ (2 * ℓ) := by
        rw [pow_add]
        field_simp

/-- **The cap on the Bell defect.** If `re tr(Ω_{ij,A} σ) ≤ C₀ κ^|A|` for all `A`, `i`, `j`, then
`re tr(K_A Φ^T σ) ≤ 3 u_A` for `|A| ≤ ℓ`, once `K ≤ n`, `C₀ κ^K ≤ q^(-2ℓ)` and
`T ≥ (E / rcSigma c) (K + 2ℓ) log q / (1 − 2q/(q² + 1))`. -/
theorem bellK_annChanW_le_of_weight (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {C₀ κ : ℝ} (hC : 0 ≤ C₀) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {σ : LatM} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (h : ∀ (A : Finset (Fin n)) i j, (latPair α A i j * σ).trace.re ≤ C₀ * κ ^ A.card) {K ℓ : ℕ} (hK : K ≤ n)
    (hKℓ : C₀ * κ ^ K ≤ 1 / (q : ℝ) ^ (2 * ℓ)) {T : ℕ}
    (hT : (reE G : ℝ) / rcSigma c * ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q /
      (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ≤ T)
    (A : Finset (Fin n)) (hA : A.card ≤ ℓ) :
    (bellK α A * annChanW (r + 1) (r' + 1) α (reW G) T σ).trace.re ≤ 3 * bellU q A := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hU : 1 / (q : ℝ) ^ (2 * ℓ) ≤ bellU q A := by
    have e : bellU q A = 1 / (q : ℝ) ^ (2 * A.card) := by
      unfold bellU
      rw [← pow_mul, mul_comm, one_div]
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq1 (by omega))
  have hρ0 : 0 < rcSigma c / (reE G : ℝ) := div_pos (rcSigma_pos c) hEpos
  have hρ1 := rcSigma_div_reE_le_one hn hconn hc
  have htr := growth_transient_le (K := K) (ℓ := ℓ) (T := T) hq hρ0 hρ1 (by rwa [one_div_div])
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have hg := latPair_annChanW_growth hq hn hconn hc hC hκ0 hκ1 hσ i j (fun B => h B i j) hK T A
  have hlam0 : 0 ≤ 1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * (rcSigma c / (reE G : ℝ)) := by
    have := (mul_le_of_le_one_right (growth_gap_pos hq).le hρ1).trans (growth_gap_le_one q)
    linarith
  have h3 := div_le_self (mul_nonneg (pow_nonneg hq0.le K) (pow_nonneg hlam0 T)) (one_le_pow₀ hq1 (n := A.card))
  linarith

/-- `bellK_annChanW_le_of_weight` for the trajectory that starts at `Φ^{T₀} σ`: the hypothesis `hcap` of
`qsec_decay_of_family_cap` with `L = ℓ`. -/
theorem bellK_annChanW_cap_of_weight (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {C₀ κ : ℝ} (hC : 0 ≤ C₀) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {σ : LatM} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (h : ∀ (A : Finset (Fin n)) i j, (latPair α A i j * σ).trace.re ≤ C₀ * κ ^ A.card) {K ℓ : ℕ} (hK : K ≤ n)
    (hKℓ : C₀ * κ ^ K ≤ 1 / (q : ℝ) ^ (2 * ℓ)) {T₀ : ℕ}
    (hT : (reE G : ℝ) / rcSigma c * ((K + 2 * ℓ : ℕ) : ℝ) * Real.log q /
      (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ≤ T₀) :
    ∀ t (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ ℓ →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) t (annChanW (r + 1) (r' + 1) α (reW G) T₀ σ)).trace.re ≤
        3 * bellU q S := by
  intro t S _ hS
  rw [← annChanW_add]
  refine bellK_annChanW_le_of_weight hq hn hconn hc hC hκ0 hκ1 hσ h hK hKℓ (hT.trans ?_) S hS
  exact_mod_cast Nat.le_add_right T₀ t

end StrongKDesign

end
