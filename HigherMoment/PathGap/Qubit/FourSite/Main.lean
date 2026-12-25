import PathGap.Qubit.FourSite.Bridge
import PathGap.Qubit.FourSite.Casimir
import PathGap.Qubit.FourSite.Clifford
import PathGap.Qubit.FourSite.Data

/-!
# The four-qubit inequality

For every order `t` and every operator `X` on `t` copies of four qubits,
`‖E₀₁ E₁₂₃ X - E₀₁₂₃ X‖ ^ 2 ≤ (4 / 21) ‖X‖ ^ 2`, where `E_S` is the twirl over the unitary group of the sites in `S`.

The proof compares the twirls with the averages over the Clifford group. For vectors fixed by the Clifford groups of the
blocks `{0, 1}`, `{2, 3}` and `{0}`, `{1, 2, 3}` the bound is `cutCliffordBound_four`. The comparison `cut_comparison` with
the data `cutData_four` carries it over to the unitary groups on each eigenspace of the Casimir operator, where the pair
defect is at least `234` (`pairDefect_ge`).

## Main result

* **`PathGap.fourSiteTheorem : FourSiteTheorem`**.

Used from other files of `PathGap/Qubit/`: `pairDefect_ge`, `C_eq_self_of_mem_cliffAll` (`FourMoments.lean`),
`pairCertificate_four_234` (`PairDataFour.lean`, through `FourSite/Tables.lean`), `regionTwirl_eq_self_iff_axisFix`,
`eq_fixProj_of_forall` (`OpSystem.lean`), `fixProj_mem_haarFixOn` (`System.lean`).
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

variable {n t : ℕ}

/-- The labels supported on the set `T` of sites. -/
def onSites (T : Finset (Fin n)) : Set (PauliLabel n) := {p | ∀ k, k ∉ T → p k = 0}

/-- **The twirl over a set of sites is the projection onto the vectors fixed by the rotations about its labels.** -/
theorem hsOp_regionTwirl (T : Finset (Fin n)) :
    hsOp (regionTwirl 2 t T) = fixProj ((opSystem n t).haarFixOn (onSites T)) := by
  refine eq_fixProj_of_forall (isHSProjection_regionTwirl 2 t T).isSymmetricProjection_hsOp fun x => ?_
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [hsOp_vecE, vecE.injective.eq_iff, regionTwirl_eq_self_iff_axisFix, vecE_mem_haarFixOn]
  rfl

lemma onSites_mono {T T' : Finset (Fin n)} (h : T ⊆ T') : onSites T ⊆ onSites T' :=
  fun _ hp k hk => hp k fun h' => hk (h h')

lemma sympl_onSites {T T' : Finset (Fin n)} (h : ∀ k, k ∉ T ∨ k ∉ T') : ∀ p ∈ onSites T, ∀ q ∈ onSites T',
    sympl p q = 0 := fun _ hp _ hq =>
  sympl_eq_zero_of_disjoint fun k => (h k).imp (hp k) (hq k)

/-- A label on one block of the cut at `c` is supported on one of two sets that contain the blocks. -/
lemma onCut_subset {c : ℕ} {T T' : Finset (Fin n)} (h : ∀ k : Fin n, k.1 < c → k ∈ T)
    (h' : ∀ k : Fin n, c ≤ k.1 → k ∈ T') {p : PauliLabel n} (hp : p ∈ onCut n c) : p ∈ onSites T ∨ p ∈ onSites T' := by
  obtain ⟨b, hb⟩ := hp
  cases b with
  | true =>
    refine Or.inl fun k hk => ?_
    by_contra h0
    have h1 := hb k h0
    rw [side, Nat.blt_eq] at h1
    exact hk (h k h1)
  | false =>
    refine Or.inr fun k hk => ?_
    by_contra h0
    have h1 := hb k h0
    rw [side, Bool.eq_false_iff, ne_eq, Nat.blt_eq, not_lt] at h1
    exact hk (h' k h1)

/-- The bound for the vectors fixed by the rotations about the labels on the blocks of the two cuts. -/
theorem norm_inner_le_onCut {y₀ y₁ : OpVec 4 t} (h0 : y₀ ∈ (opSystem 4 t).haarFixOn (onCut 4 2))
    (h1 : y₁ ∈ (opSystem 4 t).haarFixOn (onCut 4 1)) (g : fixProj (opSystem 4 t).haarAll y₀ = 0) :
    ‖inner ℂ y₀ y₁‖ ≤ √(4 / 21) * ‖y₀‖ * ‖y₁‖ := by
  refine norm_inner_le_of_casimirSpace (Real.sqrt_nonneg _) (fun L hL z₀ hz0 z₁ hz1 k0 k1 => ?_) h0 h1 g
  have hL' : L = 4 * (L / 4) := by ring
  have hR : ∀ v ∈ casimirSpace t L ⊓ (opSystem 4 t).cliffAll,
      234 * ‖v‖ ^ 2 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re := by
    rcases pairDefect_ge (t := t) (div_ne_zero hL (by norm_num : (4 : ℝ) ≠ 0)) with h | ⟨h, -⟩
    · rw [← hL'] at h
      exact fun v hv => le_trans (by nlinarith only [sq_nonneg ‖v‖]) (h v hv)
    · rw [← hL'] at h
      exact h
  refine cut_comparison (opSystem 4 t) (by norm_num) cutData_four (by norm_num) (by norm_num) (Real.sqrt_nonneg _) ?_
    (C_mem_casimirSpace L) (F_mem_casimirSpace L) (fun x hx r => C_eq_self_of_mem_cliffAll (by norm_num) hx r)
    (cutCliffordBound_four t) hR (fun v hv => gramIneq_four _ _ hv) hz0 hz1 k0 k1
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

lemma haarAll_le_haarFixOn (A : Set (PauliLabel 4)) : (opSystem 4 t).haarAll ≤ (opSystem 4 t).haarFixOn A :=
  fun _ hx p _ => (opSystem 4 t).F_eq_zero_of_mem_haarAll (by norm_num) hx p

/-- The bound for vectors fixed by the unitary groups of `{0, 1}` and of `{1, 2, 3}`. The vectors are first projected onto
those fixed by the unitary groups of `{2, 3}` and of `{0}`. -/
theorem norm_inner_le_onSites {w y : OpVec 4 t} (hw : w ∈ (opSystem 4 t).haarFixOn (onSites {0, 1}))
    (hy : y ∈ (opSystem 4 t).haarFixOn (onSites {1, 2, 3})) (g : fixProj (opSystem 4 t).haarAll w = 0) :
    ‖inner ℂ w y‖ ≤ √(4 / 21) * ‖w‖ * ‖y‖ := by
  set S := opSystem 4 t
  set w' := fixProj (S.haarFixOn (onSites {2, 3})) w with hw'
  set y' := fixProj (S.haarFixOn (onSites {0})) y with hy'
  have w1 : w' ∈ S.haarFixOn (onSites {0, 1}) :=
    S.fixProj_mem_haarFixOn (sympl_onSites (by decide)) hw
  have w2 : w' ∈ S.haarFixOn (onSites {2, 3}) := fixProj_mem _ _
  have y1 : y' ∈ S.haarFixOn (onSites {1, 2, 3}) :=
    S.fixProj_mem_haarFixOn (sympl_onSites (by decide)) hy
  have y2 : y' ∈ S.haarFixOn (onSites {0}) := fixProj_mem _ _
  have e : inner ℂ w y = inner ℂ w' y' := by
    rw [hy', inner_fixProj_right (S.haarFixOn_anti (onSites_mono (by decide)) w1), hw',
      inner_fixProj_left (S.haarFixOn_anti (onSites_mono (by decide)) hy)]
  have g' : fixProj S.haarAll w' = 0 := by
    rw [hw', fixProj_comp_of_le (haarAll_le_haarFixOn _), g]
  have k0 : w' ∈ S.haarFixOn (onCut 4 2) := fun p hp =>
    (onCut_subset (T := {0, 1}) (T' := {2, 3}) (by decide) (by decide) hp).elim (w1 p) (w2 p)
  have k1 : y' ∈ S.haarFixOn (onCut 4 1) := fun p hp =>
    (onCut_subset (T := {0}) (T' := {1, 2, 3}) (by decide) (by decide) hp).elim (y2 p) (y1 p)
  rw [e]
  refine (norm_inner_le_onCut k0 k1 g').trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_fixProj_le _ _) (Real.sqrt_nonneg _)) (norm_fixProj_le _ _)
    (norm_nonneg _) (by positivity)

/-- The bound on the product of the two projections. -/
theorem norm_comp_sub_sq_le (x : OpVec 4 t) :
    ‖fixProj ((opSystem 4 t).haarFixOn (onSites {0, 1})) (fixProj ((opSystem 4 t).haarFixOn (onSites {1, 2, 3})) x) -
      fixProj (opSystem 4 t).haarAll x‖ ^ 2 ≤ 4 / 21 * ‖x‖ ^ 2 := by
  set S := opSystem 4 t
  have hle : ∀ A, S.haarAll ≤ S.haarFixOn A := haarAll_le_haarFixOn
  set y := fixProj (S.haarFixOn (onSites {1, 2, 3})) (x - fixProj S.haarAll x) with hy
  have hyn : ‖y‖ ≤ ‖x‖ :=
    (norm_fixProj_le _ _).trans (symProj_norm_sub_le (fixProj_isSymmetricProjection _) x)
  have hyg : fixProj S.haarAll y = 0 := by
    rw [hy, fixProj_comp_of_le (hle _), map_sub, symProj_idem (fixProj_isSymmetricProjection _), sub_self]
  set w := fixProj (S.haarFixOn (onSites {0, 1})) y with hw
  have e : fixProj (S.haarFixOn (onSites {0, 1})) (fixProj (S.haarFixOn (onSites {1, 2, 3})) x) -
      fixProj S.haarAll x = w := by
    rw [hw, hy, map_sub, map_sub, fixProj_comp_of_le' (hle _), fixProj_comp_of_le' (hle _)]
  have hwg : fixProj S.haarAll w = 0 := by rw [hw, fixProj_comp_of_le (hle _), hyg]
  have h1 := norm_inner_le_onSites (fixProj_mem _ y) (fixProj_mem _ (x - fixProj S.haarAll x)) hwg
  have h2 : ‖w‖ ≤ √(4 / 21) * ‖y‖ :=
    norm_le_of_inner_le (fixProj_isSymmetricProjection _) (Real.sqrt_nonneg _)
      (by rw [norm_inner_symm, mul_right_comm]; exact h1)
  rw [e]
  calc ‖w‖ ^ 2 ≤ (√(4 / 21) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h2.trans (mul_le_mul_of_nonneg_left hyn (Real.sqrt_nonneg _))) 2
    _ = 4 / 21 * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]

end PathGap.Qubit.FourSite

namespace PathGap

open Qubit Qubit.FourSite

/-- **The four-qubit inequality**, for every order `t`. -/
theorem fourSiteTheorem : FourSiteTheorem := fun t => by
  refine (fourSiteBound_iff t).2 fun X => ?_
  have h := norm_comp_sub_sq_le (vecE X)
  have hu : fixProj (opSystem 4 t).haarAll = hsOp (regionTwirl 2 t Finset.univ) := by
    rw [← hsOp_globalTwirlL (by norm_num), globalTwirlL_eq_regionTwirl]
  rwa [hu, ← hsOp_regionTwirl, ← hsOp_regionTwirl, hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub] at h

end PathGap

end
