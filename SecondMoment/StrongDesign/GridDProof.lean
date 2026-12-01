import StrongDesign.GridDIso
import StrongDesign.GridProof
import StrongDesign.ProofMeasurable
import StrongDesign.LightconeProof

/-!
# Explicit depth bound for brickwork on a `D`-dimensional grid: proof

Proofs of the statements of `GridDStatement.lean`.

## Main results

* `StrongDesign.GridD.matchingBound_gridD`: every `D`-grid window satisfies `MatchingBound (L ^ D) (fD D)`,
  `fD D s = max 1 ((1 − 2^(−1/D)) s^((D−1)/D))`, from the matching isoperimetry `iso_match_gridD`
  (`GridDIso.lean`).
* `StrongDesign.GridD.sigma_le`: `Σ_f ≤ D L / (2^(1/D) − 1) ≤ D² L / log 2` for `f = fD D` and `n = L ^ D`, from
  `∑_{s ≤ N} s^(−(D−1)/D) ≤ D N^(1/D)` (telescoping), `2^(1/D) N^(1/D) ≤ L` for `N ≤ L^D / 2` and
  `2^(1/D) ≥ 1 + log 2 / D`.
* `StrongDesign.GridD.isWindow_of_gridD`: a `D`-grid window is a window (its graph is connected).
* `StrongDesign.gridDBrickwork : GridDBrickwork`, `StrongDesign.gridDBrickworkMeas : GridDBrickworkMeas`: through
  `tau_le_3b` and `strongDesignTheoremMeas` with `f = fD D`.
* `StrongDesign.gridDLightcone : GridDLightcone`: the digit sum changes by at most `1` along a grid edge and is `0`
  at one corner and `D (L − 1)` at the opposite one (`tau_ge_of_potential`, `LightconeProof.lean`).
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.GridD

variable {D L : ℕ}

/-! ## The matching bound of a `D`-grid window -/

/-- The function `f(s) = max(1, (1 − 2^(−1/D)) s^((D−1)/D))` used for `D`-grid windows. -/
def fD (D s : ℕ) : ℝ := max 1 ((1 - (rD D)⁻¹) * ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1))

theorem admissible_fD (n : ℕ) (hD : 1 ≤ D) : AdmissibleF n (fD D) := by
  refine ⟨fun s _ _ => le_max_left _ _, fun s t _ hst _ => ?_⟩
  have h : (s : ℝ) ≤ t := by exact_mod_cast hst
  unfold fD
  refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ (one_sub_rD_inv_pos hD).le)
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)) _

theorem matchingBound_gridD (hD : 1 ≤ D) (hL : 2 ≤ L) (B : List (Edge (L ^ D))) (hB : IsGridDWindow L D B) :
    MatchingBound (L ^ D) (fD D) B := by
  intro A hA
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  have : Nonempty (Edge (L ^ D)) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  choose! g hgB hgS using hB.2
  have hA0 : A.card ≠ 0 := by
    intro h; exact hA (Or.inl (card_eq_zero.1 h))
  have hA1 : A.card < L ^ D := by
    have : A ≠ univ := fun h => hA (Or.inr h)
    have := card_lt_card (lt_of_le_of_ne (subset_univ A) this)
    simpa using this
  have hs : 1 ≤ min A.card (L ^ D - A.card) := by omega
  obtain ⟨M, hMsub, hMd, hMc⟩ := iso_match_gridD hD (by omega) A hs
  have hset : ∀ p ∈ bdGD L D A, ({(g p.1 p.2).1.1, (g p.1 p.2).1.2} : Finset (Fin (L ^ D))) =
      {p.1, p.2} := by
    intro p hp
    simp only [bdGD, mem_filter, mem_univ, true_and] at hp
    have h := hgS p.1 p.2 hp.2.2
    unfold edgeSym at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  have hgM : ∀ p ∈ M, g p.1 p.2 ∈ B := by
    intro p hp
    have := (mem_filter.1 (hMsub hp)).2
    exact hgB p.1 p.2 this.2.2
  have hinj : Set.InjOn (fun p : Fin (L ^ D) × Fin (L ^ D) => g p.1 p.2) M := by
    intro p hp p' hp' he
    by_contra hne
    have hd := hMd p hp p' hp' hne
    have h1 := hset p (hMsub hp)
    have h2 := hset p' (hMsub hp')
    simp only at he
    rw [← h1, ← h2, he] at hd
    simp at hd
  refine ⟨M.image fun p => g p.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact hgM p hp
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have hp' := (mem_filter.1 (hMsub hp)).2
    have h := hgS p.1 p.2 hp'.2.2
    unfold edgeSym at h
    unfold IsConflict
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨hp'.1, hp'.2.1⟩
    · right; rw [h1, h2]; exact ⟨hp'.2.1, hp'.1⟩
  · intro e he e' he' hee'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    have hpp : p ≠ p' := fun h => hee' (by rw [h])
    rw [hset p (hMsub hp), hset p' (hMsub hp')]
    exact hMd p hp p' hp' hpp
  · rw [card_image_of_injOn hinj]
    unfold fD
    refine max_le ?_ hMc
    have ht : (1 : ℝ) ≤ ((((min A.card (L ^ D - A.card) : ℕ) : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) :=
      one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hs) (by positivity))
    have hc := one_sub_rD_inv_pos hD
    have hpos : (0 : ℝ) < M.card := lt_of_lt_of_le (by nlinarith) hMc
    have : 0 < M.card := by exact_mod_cast hpos
    exact_mod_cast this

/-! ## `Σ_f ≤ D² L / log 2` -/

theorem pow_sub_pow_le (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ k : ℕ, a ^ (k + 1) - b ^ (k + 1) ≤ ((k : ℝ) + 1) * a ^ k * (a - b)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_le a b hb hab k
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    rw [e]
    have h2 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * (((k : ℝ) + 1) * a ^ k * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : b ^ (k + 1) * (a - b) ≤ a ^ (k + 1) * (a - b) := mul_le_mul_of_nonneg_right h1 (by linarith)
    calc _ ≤ a * (((k : ℝ) + 1) * a ^ k * (a - b)) + a ^ (k + 1) * (a - b) := add_le_add h2 h3
      _ = (((k + 1 : ℕ) : ℝ) + 1) * a ^ (k + 1) * (a - b) := by push_cast; ring

/-- `∑_{s=1}^N s^(−(D−1)/D) ≤ D N^(1/D)`. -/
theorem sum_inv_rt_le (hD : 1 ≤ D) : ∀ N : ℕ,
    ∑ s ∈ Icc 1 N, 1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) ≤ D * (N : ℝ) ^ ((D : ℝ)⁻¹)
  | 0 => by
    have : (D : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show D ≠ 0 by omega))
    simp [Real.zero_rpow this]
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_inv_rt_le hD N
    have hD0 : (0 : ℝ) ≤ (D : ℝ)⁻¹ := by positivity
    set a := (((N + 1 : ℕ) : ℝ)) ^ ((D : ℝ)⁻¹) with ha
    set b := ((N : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) with hb
    have hb0 : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) hD0
    have ha1 : 1 ≤ a := Real.one_le_rpow (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hD0
    have haD : a ^ D = (N : ℝ) + 1 := by
      rw [ha, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)]; push_cast; ring
    have hbD : b ^ D = (N : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
    have key := pow_sub_pow_le a b hb0 hab (D - 1)
    rw [show D - 1 + 1 = D by omega, haD, hbD] at key
    have hD1 : ((D - 1 : ℕ) : ℝ) + 1 = D := by
      rw [Nat.cast_sub hD]; push_cast; ring
    rw [hD1] at key
    have hpos : 0 < a ^ (D - 1) := pow_pos (by linarith) _
    have h1 : 1 / a ^ (D - 1) ≤ D * (a - b) := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith

/-- `Σ_f ≤ D L / (2^(1/D) − 1) ≤ D² L / log 2` for `f = fD D` and `n = L ^ D`. -/
theorem sigma_le (hD : 1 ≤ D) : sigmaF (L ^ D) (fD D) ≤ (D : ℝ) ^ 2 * L / Real.log 2 := by
  unfold sigmaF
  set c : ℝ := 1 - (rD D)⁻¹ with hcdef
  have hc0 : 0 < c := one_sub_rD_inv_pos hD
  have step : ∀ s ∈ Icc 1 (L ^ D / 2),
      1 / fD D s ≤ c⁻¹ * (1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
    have hpos : 0 < ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1) :=
      pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hs1) _) _
    unfold fD
    calc 1 / max 1 (c * ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1))
        ≤ 1 / (c * ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) :=
          one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = c⁻¹ * (1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)) := by field_simp
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  have h1 := sum_inv_rt_le hD (L ^ D / 2)
  set x : ℝ := ((L ^ D / 2 : ℕ) : ℝ) ^ ((D : ℝ)⁻¹) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : rD D * x ≤ L := by
    refine rD_mul_rpow_le hD (Nat.cast_nonneg _) ?_
    have : 2 * (L ^ D / 2) ≤ L ^ D := Nat.mul_div_le _ _
    exact_mod_cast this
  have hr1 := one_lt_rD hD
  have hrg := rD_ge D
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hr0 : rD D ≠ 0 := by positivity
  have hr1' : rD D - 1 ≠ 0 := by linarith
  have hcinv : c⁻¹ = rD D / (rD D - 1) := by
    rw [hcdef]; field_simp
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  calc c⁻¹ * ∑ s ∈ Icc 1 (L ^ D / 2), 1 / ((s : ℝ) ^ ((D : ℝ)⁻¹)) ^ (D - 1)
      ≤ c⁻¹ * (D * x) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = D * (rD D * x) / (rD D - 1) := by rw [hcinv]; ring
    _ ≤ D * L / (rD D - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hD0.le) (by linarith)
    _ ≤ D * L / (Real.log 2 / D) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (D : ℝ) ^ 2 * L / Real.log 2 := by field_simp

/-! ## `D`-grid windows are windows -/

theorem adj_gate {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) {x y : Fin (L ^ D)}
    (h : gridDAdj L D x y) : (gateGraph B).Adj x y := by
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, gridDAdj_ne h⟩
  obtain ⟨e, he, hs⟩ := hB.2 x y h
  exact ⟨e, he, hs.symm⟩

theorem reach_zero (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) :
    ∀ k : ℕ, ∀ f : Fin D → Fin L, ∑ i, (f i).1 = k →
      (gateGraph B).Reachable (finFunctionFinEquiv f) (finFunctionFinEquiv fun _ => ⟨0, hL⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    by_cases h0 : ∀ i, (f i).1 = 0
    · have : f = fun _ => ⟨0, hL⟩ := funext fun i => Fin.ext (h0 i)
      rw [this]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      set g := Function.update f i ⟨(f i).1 - 1, by omega⟩ with hg
      have hadj : adjF f g :=
        ⟨i, fun j hj => by simp [hg, Function.update_of_ne hj], Or.inr (by simp [hg]; omega)⟩
      have hsum : ∑ j, (g j).1 + 1 = ∑ j, (f j).1 := by
        rw [← Finset.add_sum_erase _ (fun j => (g j).1) (mem_univ i),
          ← Finset.add_sum_erase _ (fun j => (f j).1) (mem_univ i)]
        have : ∑ j ∈ univ.erase i, (g j).1 = ∑ j ∈ univ.erase i, (f j).1 :=
          sum_congr rfl fun j hj => by simp [hg, Function.update_of_ne (ne_of_mem_erase hj)]
        rw [this]
        simp only [hg, Function.update_self]
        omega
      have hadj' : gridDAdj L D (finFunctionFinEquiv f) (finFunctionFinEquiv g) := by
        rw [gridDAdj_iff]; simpa using hadj
      exact (adj_gate hB hadj').reachable.trans (ih _ (by omega) g rfl)

theorem isWindow_of_gridD (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) : IsWindow B :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨finFunctionFinEquiv fun _ => ⟨0, hL⟩, fun w => by
      have := reach_zero hL hB _ (finFunctionFinEquiv.symm w) rfl
      rw [Equiv.apply_symm_apply] at this
      exact this.symm⟩

/-! ## Assembly -/

theorem hasWindows_gridD (hD : 1 ≤ D) (hL : 2 ≤ L) {M R : ℕ} (S : Fin M → Edge (L ^ D))
    (h : HasWindows S R (IsGridDWindow L D)) :
    HasWindows S R (fun B => IsWindow B ∧ MatchingBound (L ^ D) (fD D) B) :=
  hasWindows_mono (fun B hB => ⟨isWindow_of_gridD (by omega) hB, matchingBound_gridD hD hL B hB⟩) h

theorem bound_gridD (hD : 1 ≤ D) {R : ℕ} {ε : ℝ}
    (hR : 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε) + 510 ≤ R) :
    54 * sigmaF (L ^ D) (fD D) + 97 * Real.log (((L ^ D : ℕ) : ℝ) ^ 2 / ε) + 510 ≤ R := by
  have h1 := sigma_le (L := L) hD
  have hlog := Real.log_two_gt_d9
  have h2 : 54 * ((D : ℝ) ^ 2 * L / Real.log 2) ≤ 78 * (D : ℝ) ^ 2 * L := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ (D : ℝ) ^ 2 * L := by positivity
    nlinarith
  have e : ((L ^ D : ℕ) : ℝ) ^ 2 = (L : ℝ) ^ (2 * D) := by push_cast; ring
  rw [e]
  linarith

theorem two_le_pow (hD : 1 ≤ D) (hL : 2 ≤ L) : 2 ≤ L ^ D :=
  hL.trans (le_self_pow (by omega) (by omega))

/-- The digit sum changes by at most one along a grid edge. -/
theorem adjF_pot {f g : Fin D → Fin L} (h : adjF f g) :
    ∑ i, (f i).1 ≤ ∑ i, (g i).1 + 1 ∧ ∑ i, (g i).1 ≤ ∑ i, (f i).1 + 1 := by
  obtain ⟨i, h1, h2⟩ := h
  rw [← Finset.add_sum_erase _ (fun j => (f j).1) (mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (g j).1) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (f j).1 = ∑ j ∈ univ.erase i, (g j).1 :=
    sum_congr rfl fun j hj => by rw [h1 j (ne_of_mem_erase hj)]
  rw [this]
  omega

end StrongDesign.GridD

namespace StrongDesign

open GridD

/-- `D`-dimensional brickwork: `R ≥ 78 D² L + 97 log(L^(2D)/ε) + 510` grid windows give `τ(S), τ(S^rev) ≤ ε`. -/
theorem gridDBrickwork : GridDBrickwork := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  have hn := two_le_pow hD hL
  have hW' := hasWindows_gridD hD hL S hW
  have hR' := bound_gridD hD hR
  refine ⟨tau_le_3b S (fD D) ε hn hq hε hε1 (admissible_fD _ hD) hW' hR',
    tau_le_3b (rev S) (fD D) ε hn hq hε hε1 (admissible_fD _ hD) ?_ hR'⟩
  exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, matchingBound_reverse hB.2⟩) hW'

/-- `D`-dimensional brickwork in measurable error. -/
theorem gridDBrickworkMeas : GridDBrickworkMeas := by
  intro L D q M R _ S ε hD hL hq hε hε1 hW hR
  exact strongDesignTheoremMeas (L ^ D) q M R S (fD D) ε (two_le_pow hD hL) hq hε hε1 (admissible_fD _ hD)
    (hasWindows_gridD hD hL S hW) (bound_gridD hD hR)

/-- The `D`-dimensional grid: depth `R < D (L − 1)` gives `τ(S), τ(S^rev) ≥ 1 − q^{−2}`. -/
theorem gridDLightcone : GridDLightcone := by
  intro L D q M R _ S hq hG hS hR
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hR
    · exact h
  refine tau_ge_of_potential hq hS (fun x => ∑ i, (finFunctionFinEquiv.symm x i).1)
    (fun k => adjF_pot ((gridDAdj_iff _ _).1 (hG k)))
    (y := finFunctionFinEquiv fun _ => ⟨0, hL⟩) (x := finFunctionFinEquiv fun _ => ⟨L - 1, by omega⟩) ?_
  simpa using hR

end StrongDesign
