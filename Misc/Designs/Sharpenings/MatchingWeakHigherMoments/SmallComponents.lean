import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.MatchingDesign
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.TreeFamily

/-!
# Small components after a constant number of layers

After `s` random perfect matchings the component on `w` sites of every positive semidefinite input is at most `z^w`, relative to
the reference, for `w ≤ η n`. The numbers `s` and `η` depend on `q`, `t` and `z` only. This also holds after any larger number
of layers, because the first layers map positive semidefinite inputs to positive semidefinite ones and keep the reference.

## Main results

* `compNorm_matchOut_le_listAvg`: the component of the averaged output is at most the average of the components;
* **`exists_compNorm_le_pow`**: the bound `z^w` for the components on `w ≤ η n` sites.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

namespace Ops

/-! ## The triangle inequality for averages -/

theorem hsNorm_smul_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (X : Matrix ι ι ℂ) :
    hsNorm (c • X) = c * hsNorm X := by
  unfold hsNorm
  rw [hsN_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem hsNorm_sum_smul_le {ι J : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (Z : J → Matrix ι ι ℂ)
    (S : Finset J) : hsNorm (∑ i ∈ S, c • Z i) ≤ ∑ i ∈ S, c * hsNorm (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, hsNorm, hsN_zero, Real.sqrt_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hsNorm_add_le _ _).trans (add_le_add (hsNorm_smul_of_nonneg hc (Z i)).le ih)

/-! ## The layers in both orders -/

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The permutations in reversed order. -/
def revEquiv (n s : ℕ) : (Fin s → Equiv.Perm (Fin n)) ≃ (Fin s → Equiv.Perm (Fin n)) where
  toFun σ i := σ i.rev
  invFun σ i := σ i.rev
  left_inv σ := funext fun i => congrArg σ (Fin.rev_rev i)
  right_inv σ := funext fun i => congrArg σ (Fin.rev_rev i)

theorem layersOf_revEquiv {s : ℕ} (σ : Fin s → Equiv.Perm (Fin n)) :
    layersOf (List.ofFn (revEquiv n s σ)) = matchSched σ := by
  have h : (fun i : Fin s => revEquiv n s σ i.rev) = σ := funext fun i => congrArg σ (Fin.rev_rev i)
  unfold layersOf matchSched
  rw [reverse_ofFn, h]
  simp only [List.map_ofFn, Function.comp_def]

/-! ## The reference is kept -/

theorem depol_univ_chanList (hq : 1 ≤ q) (l : List (Edge n)) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depol Finset.univ (chanList t 0 α l Y) = depol Finset.univ Y := by
  induction l generalizing Y with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, ih, depol_gateCE_of_mem hq (Finset.mem_univ _) (Finset.mem_univ _)]

theorem refNorm_matchOut (hq : 1 ≤ q) (T : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    refNorm (matchOut t 0 α n T Y) = refNorm Y := by
  have h : depol Finset.univ (matchOut t 0 α n T Y) = depol Finset.univ Y := by
    have h1 : ∀ σ : Fin T → Equiv.Perm (Fin n),
        depol Finset.univ ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • chanList t 0 α (matchSched σ) Y) =
          (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • depol Finset.univ Y := fun σ => by
      rw [LinearMap.map_smul_of_tower, depol_univ_chanList hq]
    rw [matchOut_apply, map_sum, Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.sum_smul, sum_matchWeight, one_smul]
  unfold refNorm
  rw [h]

/-! ## One list of layers -/

/-- The powers in the bound of `familyBound_layersOf`. -/
theorem sqrt_family_eq {Q u x z₁ C₁ : ℝ} (hz : 0 ≤ z₁) (hC : 0 ≤ C₁) (h1 : 32 * x * Q * u = z₁ ^ 2)
    (h2 : 4 * Q * u = C₁ ^ 2) (g b : ℕ) :
    Real.sqrt ((32 * x * Q) ^ g * (4 * Q) ^ b * u ^ (g + b)) = z₁ ^ g * C₁ ^ b := by
  have e : (32 * x * Q) ^ g * (4 * Q) ^ b * u ^ (g + b) = (z₁ ^ g * C₁ ^ b) ^ 2 := by
    calc (32 * x * Q) ^ g * (4 * Q) ^ b * u ^ (g + b) = (32 * x * Q * u) ^ g * (4 * Q * u) ^ b := by
          rw [mul_pow (32 * x * Q) u g, mul_pow (4 * Q) u b, pow_add]
          generalize (32 * x * Q) ^ g = v1
          generalize (4 * Q) ^ b = v2
          ring
      _ = (z₁ ^ g * C₁ ^ b) ^ 2 := by
          rw [h1, h2]
          ring
  rw [e, Real.sqrt_sq (mul_nonneg (pow_nonneg hz g) (pow_nonneg hC b))]

theorem compNorm_layersOf_le (hq : 1 ≤ q) (hn : Even n) {x z₁ C₁ : ℝ} (hx0 : 0 ≤ x) (hz : 0 < z₁) (hC : 0 ≤ C₁)
    (h1 : 32 * x * (q : ℝ) ^ (2 * t) * (q : ℝ) ^ t = z₁ ^ 2) (h2 : 4 * (q : ℝ) ^ (2 * t) * (q : ℝ) ^ t = C₁ ^ 2)
    (Λ : List (Equiv.Perm (Fin n))) (hx : TreeDefect q t Λ.length x) (π : Equiv.Perm (Fin t)) (B : Finset (Fin n))
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    compNorm π B (chanList t 0 α (layersOf Λ) Y) ≤
      z₁ ^ B.card * refNorm Y * (C₁ / z₁) ^ (badSites Λ B).card := by
  have hbad : (badSites Λ B).card ≤ B.card := Finset.card_le_card fun i hi => (mem_badSites.1 hi).1
  obtain ⟨g, hg⟩ : ∃ g, g = B.card - (badSites Λ B).card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (badSites Λ B).card := ⟨_, rfl⟩
  have hgb : B.card = g + b := by omega
  have hc : 0 ≤ (32 * x * (q : ℝ) ^ (2 * t)) ^ (B.card - (badSites Λ B).card) *
      (4 * (q : ℝ) ^ (2 * t)) ^ (badSites Λ B).card := by positivity
  have h := compNorm_chanList_le hq hc (familyBound_layersOf hq hn hx0 Λ hx B) π hY
  rw [← hg, ← hb, hgb, pow_mul (q : ℝ) t (g + b), sqrt_family_eq hz.le hC h1 h2 g b] at h
  rw [← hb, hgb]
  refine h.trans_eq ?_
  have hz' : z₁ ^ b ≠ 0 := (pow_pos hz b).ne'
  have e : z₁ ^ b * (C₁ ^ b / z₁ ^ b) = C₁ ^ b := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hz'
  rw [div_pow, pow_add]
  calc z₁ ^ g * C₁ ^ b * refNorm Y = z₁ ^ g * (z₁ ^ b * (C₁ ^ b / z₁ ^ b)) * refNorm Y := by rw [e]
    _ = z₁ ^ g * z₁ ^ b * refNorm Y * (C₁ ^ b / z₁ ^ b) := by ring

end Ops

open Ops

/-- The component of the averaged output is at most the average of the components. -/
theorem compNorm_matchOut_le_listAvg {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm (Fin t))
    (B : Finset (Fin n)) (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    compNorm π B (matchOut t 0 α n s Y) ≤ listAvg n s fun Λ => compNorm π B (chanList t 0 α (layersOf Λ) Y) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 : siteComp B (permR n q α π * matchOut t 0 α n s Y) =
      ∑ σ : Fin s → Equiv.Perm (Fin n), c • siteComp B (permR n q α π * chanList t 0 α (matchSched σ) Y) := by
    rw [matchOut_apply, ← hc, Matrix.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_smul, LinearMap.map_smul_of_tower]
  have h2 : ∑ σ : Fin s → Equiv.Perm (Fin n), compNorm π B (chanList t 0 α (matchSched σ) Y) =
      ∑ τ : Fin s → Equiv.Perm (Fin n), compNorm π B (chanList t 0 α (layersOf (List.ofFn τ)) Y) :=
    Fintype.sum_equiv (revEquiv n s) _ _ fun σ => by rw [layersOf_revEquiv]
  have h3 : compNorm π B (matchOut t 0 α n s Y) ≤
      ∑ σ : Fin s → Equiv.Perm (Fin n), c * compNorm π B (chanList t 0 α (matchSched σ) Y) := by
    show hsNorm (siteComp B (permR n q α π * matchOut t 0 α n s Y)) ≤ _
    rw [h1]
    exact hsNorm_sum_smul_le hc0 _ Finset.univ
  refine h3.trans_eq ?_
  unfold listAvg
  rw [← Finset.mul_sum, h2, hc]

/-- **Small components after a constant number of layers.** -/
theorem exists_compNorm_le_pow {q : ℕ} (hq : 2 ≤ q) (t : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ (s : ℕ) (η : ℝ), 0 < η ∧ ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), 2 ≤ n → Even n → Y.PosSemidef →
      ∀ (T : ℕ) (π : Equiv.Perm (Fin t)) (B : Finset (Fin n)), s ≤ T → (B.card : ℝ) ≤ η * n →
        compNorm π B (matchOut t 0 α n T Y) ≤ z ^ B.card * refNorm Y := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (2 * t) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (q : ℝ) ^ t := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact pow_pos hq0 _
  have hu0 : 0 < u := by
    rw [hu]
    exact pow_pos hq0 _
  -- the constants
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (4 * Q * u) := ⟨_, rfl⟩
  have hC0 : 0 < C₁ := by
    rw [hC₁]
    exact Real.sqrt_pos.2 (by positivity)
  have h2 : 4 * Q * u = C₁ ^ 2 := by
    rw [hC₁, Real.sq_sqrt (by positivity)]
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℝ, z₁ = min (z / 2) C₁ := ⟨_, rfl⟩
  have hz0 : 0 < z₁ := by
    rw [hz₁]
    exact lt_min (by linarith only [hz]) hC0
  have hz2 : z₁ * 2 ≤ z := by
    have h : z₁ ≤ z / 2 := by
      rw [hz₁]
      exact min_le_left _ _
    linarith only [h]
  have hzC : z₁ ≤ C₁ := by
    rw [hz₁]
    exact min_le_right _ _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = z₁ ^ 2 / (32 * (Q * u)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have h1 : 32 * x * Q * u = z₁ ^ 2 := by
    have h : x * (32 * (Q * u)) = z₁ ^ 2 := by
      rw [hx]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← h]
    ring
  obtain ⟨s, hs⟩ := exists_treeDefect hq t hx0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₁ / z₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact (one_le_div hz0).2 hzC
  have hK0 : 0 < K := by linarith only [hK1]
  have hM : 0 < K ^ 2 * (4 : ℝ) ^ s := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨s, Real.log 2 / (K ^ 2 * 4 ^ s), div_pos hlog hM, ?_⟩
  intro n α _ _ Y hn2 hn hY T π B hT hB
  have hn0 : (0 : ℝ) < n := by
    have h : 0 < n := by omega
    exact_mod_cast h
  -- the first `T - s` layers
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = matchOut t 0 α n (T - s) Y := ⟨_, rfl⟩
  have hYp : Y'.PosSemidef := by
    rw [hY']
    exact posSemidef_matchOut t 0 α (T - s) hY
  have hYr : refNorm Y' = refNorm Y := by
    rw [hY']
    exact refNorm_matchOut hq1 (T - s) Y
  have hsplit : matchOut t 0 α n T Y = matchOut t 0 α n s Y' := by
    rw [hY', ← matchOut_add, Nat.sub_add_cancel hT]
  have hr : 0 ≤ refNorm Y := hsNorm_nonneg _
  -- the last `s` layers
  have h3 : listAvg n s (fun Λ => compNorm π B (chanList t 0 α (layersOf Λ) Y')) ≤
      listAvg n s (fun Λ => z₁ ^ B.card * refNorm Y * K ^ (badSites Λ B).card) := by
    unfold listAvg
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [hQ, hu] at h1 h2
    have h := compNorm_layersOf_le hq1 hn hx0.le hz0 hC0.le h1 h2 (List.ofFn τ) (by rwa [List.length_ofFn]) π B hYp
    rwa [hYr, ← hK] at h
  have h4 : K ^ 2 * 4 ^ s * (B.card : ℝ) ^ 2 / n ≤ (B.card : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ hn0]
    have h5 : K ^ 2 * 4 ^ s * (B.card : ℝ) ≤ Real.log 2 * n := by
      have h6 := mul_le_mul_of_nonneg_left hB hM.le
      have h7 : K ^ 2 * 4 ^ s * (Real.log 2 / (K ^ 2 * 4 ^ s) * n) = Real.log 2 * n := by
        calc K ^ 2 * 4 ^ s * (Real.log 2 / (K ^ 2 * 4 ^ s) * n) =
              Real.log 2 / (K ^ 2 * 4 ^ s) * (K ^ 2 * 4 ^ s) * n := by
                generalize Real.log 2 / (K ^ 2 * 4 ^ s) = v
                ring
          _ = Real.log 2 * n := by rw [div_mul_cancel₀ _ hM.ne']
      rwa [h7] at h6
    have h8 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) B.card)
    have e1 : (B.card : ℝ) * (K ^ 2 * 4 ^ s * (B.card : ℝ)) = K ^ 2 * 4 ^ s * (B.card : ℝ) ^ 2 := by ring
    have e2 : (B.card : ℝ) * (Real.log 2 * n) = (B.card : ℝ) * Real.log 2 * n := by ring
    rw [e1, e2] at h8
    exact h8
  have h5 : listAvg n s (fun Λ => K ^ (badSites Λ B).card) ≤ 2 ^ B.card := by
    refine (listAvg_pow_badSites_le hn hn2 s hK1 B).trans ((Real.exp_le_exp.2 h4).trans_eq ?_)
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hsplit]
  refine ((compNorm_matchOut_le_listAvg π B s Y').trans h3).trans ?_
  rw [listAvg_const_mul]
  calc z₁ ^ B.card * refNorm Y * listAvg n s (fun Λ => K ^ (badSites Λ B).card) ≤
        z₁ ^ B.card * refNorm Y * 2 ^ B.card :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (pow_nonneg hz0.le _) hr)
    _ = (z₁ * 2) ^ B.card * refNorm Y := by
        rw [mul_pow]
        ring
    _ ≤ z ^ B.card * refNorm Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz2 _) hr

end StrongKDesign.MatchWeak

end
