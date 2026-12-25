import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.Interface
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SameLayer
import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery
import Designs.TwoCopies.LabelChain.TotalVariation

/-!
# Random perfect matchings, two queries in the same direction

By `advantage_same_le_labelKernel` the advantage is at most the total variation distance between the rows of the averaged
label chain and the sector projection. Two label strings of equal parity are joined by at most `n/2` steps that each change
two labels, and `layerMean_edgeBound` follows one such step through the layers: after `T` layers the two copies differ with
probability at most `2 n ρ^T`.

## Main results

* `edge_after_layers`: the bound for one step after `T` layers.
* **`matchingSameDirection : MatchingSameDirection`**: the advantage is at most `2 (n - 1)² ρ^T`, `ρ = matchingRate q`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

theorem matchingRate_mem (hq : 2 ≤ q) : 1 / 2 ≤ matchingRate q ∧ matchingRate q ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have h1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  unfold matchingRate
  generalize 2 / ((q : ℝ) ^ 2 + 1) = u at h0 h1
  constructor <;> nlinarith

theorem labelKernel_matchingBlock (g : Config n → ℝ) :
    labelKernel q (matchingBlock n) *ᵥ g = layerMean (q : ℝ) g := by
  funext x
  simp only [Matrix.mulVec, dotProduct, labelKernel_apply, layerMean, RandomSchedule.mean, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun y _ => ?_
  change 1 / (n.factorial : ℝ) * schedKernel (q : ℝ) ((matchLayer σ).map toGate) x y * g y = _
  ring

/-- The gates of a layer are disjoint, so their order does not matter. -/
theorem labelKernel_matchingBlock_rev (hq : 2 ≤ q) :
    labelKernel q (matchingBlock n).rev = labelKernel q (matchingBlock n) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ σ : Equiv.Perm (Fin n), schedKernel (q : ℝ) ((matchLayer σ).reverse.map toGate) =
      schedKernel (q : ℝ) ((matchLayer σ).map toGate) := fun σ => by
    have h := pairwise_gateAt σ _ (List.nodup_finRange (n / 2))
    rw [← layer_toGate] at h
    exact (schedKernel_perm hq' ((List.reverse_perm (matchLayer σ)).symm.map toGate) h).symm
  ext x y
  rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev]
  exact Finset.sum_congr rfl fun σ _ => congrArg (_ * · x y) (key σ)

theorem labelKernel_matchingSchedule (T : ℕ) :
    labelKernel q (matchingSchedule n T) = labelKernel q (matchingBlock n) ^ T := by
  rw [← labelKernel_concat_replicate]
  ext x y
  exact (mean_concat_matchingBlock T fun S => schedKernel (q : ℝ) (S.map toGate) x y).symm

theorem labelKernel_matchingSchedule_rev (hq : 2 ≤ q) (T : ℕ) :
    labelKernel q (matchingSchedule n T).rev = labelKernel q (matchingBlock n) ^ T := by
  rw [← labelKernel_matchingBlock_rev hq, ← labelKernel_concat_replicate]
  ext x y
  rw [labelKernel_apply, labelKernel_apply, RandomSchedule.mean_rev]
  have h := RandomSchedule.mean_rev_concat (List.replicate T (matchingBlock n))
    fun S => schedKernel (q : ℝ) (S.map toGate) x y
  rw [List.map_replicate, List.reverse_replicate] at h
  rw [← h, RandomSchedule.mean_rev]
  exact (mean_concat_matchingBlock T fun S => schedKernel (q : ℝ) (S.reverse.map toGate) x y).symm

/-- **One step after `T` layers.** Two strings that differ at two sites: the bound for the average of a function with values
in `[0, 1]`. -/
theorem edge_after_layers (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) {f : Config n → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (T : ℕ) (e : Gate n) (z : Config n) :
    |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z - ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤
      edgeBound (n * matchingRate q ^ T - (n - 1) * (((n : ℝ) - 2) / (n - 1) / 2) ^ T)
        ((((n : ℝ) - 2) / (n - 1) / 2) ^ T) ((n : ℝ) - 2) z e.fst e.snd := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  obtain ⟨hρ, -⟩ := matchingRate_mem hq
  set ρ := matchingRate q with hρdef
  set s := ((n : ℝ) - 2) / (n - 1) / 2 with hs
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hs0 : 0 ≤ s := div_nonneg (div_nonneg (by linarith) hn1.le) zero_le_two
  have hgap : ((n : ℝ) - 1) * s = (n - 2) / 2 := by
    rw [hs]
    field_simp
  have hsρ : s ≤ ρ := by
    refine le_trans ?_ hρ
    have : ((n : ℝ) - 1) * s ≤ (n - 1) * (1 / 2) := by rw [hgap]; linarith
    exact le_of_mul_le_mul_left this hn1
  induction T generalizing e z with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero, pow_zero]
    obtain ⟨h1, h2⟩ := hf z
    obtain ⟨h3, h4⟩ := hf (e.flip z)
    have h5 : |f z - f (e.flip z)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    unfold edgeBound
    split_ifs
    · have : 0 ≤ (spinSum z - spin (z e.fst) - spin (z e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2 := by positivity
      linarith
    · exact h5
  | succ T ih =>
    have hsT : 0 ≤ s ^ T := pow_nonneg hs0 T
    have hle : s ^ T ≤ ρ ^ T := pow_le_pow_left₀ hs0 hsρ T
    have hp : 0 ≤ n * ρ ^ T - (n - 1) * s ^ T := by nlinarith
    have h := layerMean_edgeBound hq' hn hn10 hp hsT ih e z
    rw [pow_succ', ← Matrix.mulVec_mulVec, labelKernel_matchingBlock]
    refine h.trans ?_
    have e1 : ((n : ℝ) - 2) / (n - 1) * (s ^ T / 2) = s ^ (T + 1) := by
      rw [pow_succ, hs]
      ring
    have e2 : (1 / 2 + 2 * (2 / ((q : ℝ) ^ 2 + 1)) / 3 - (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 / 6) *
        (n * ρ ^ T - (n - 1) * s ^ T) + s ^ T / 2 ≤ n * ρ ^ (T + 1) - (n - 1) * s ^ (T + 1) := by
      change ρ * _ + _ ≤ _
      have h1 : s ^ T / 2 ≤ (n - 1) * (ρ - s) * s ^ T := by
        have h2 : 1 / 2 ≤ ((n : ℝ) - 1) * (ρ - s) := by
          rw [mul_sub, hgap]
          nlinarith
        nlinarith
      rw [pow_succ, pow_succ]
      linarith
    rw [e1]
    unfold edgeBound
    split_ifs
    · exact mul_le_mul_of_nonneg_right e2 (by positivity)
    · exact le_rfl

/-- The distance of the rows of the averaged label chain from the sector projection. -/
theorem sum_pos_sector_sub_matching_le (hq : 2 ≤ q) (hn : Even n) (hn10 : 10 ≤ n) (T : ℕ) (σ : Config n) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - (labelKernel q (matchingBlock n) ^ T) σ τ) 0 ≤
      2 * ((n : ℝ) - 1) ^ 2 * matchingRate q ^ T := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  obtain ⟨hρ, -⟩ := matchingRate_mem hq
  have hρT : 0 ≤ matchingRate q ^ T := pow_nonneg (by linarith) T
  refine sum_pos_sector_sub_le_of_osc hq1 _ ?_ ?_ (fun f hf x y hxy => ?_) σ
  · rw [← labelKernel_matchingSchedule]
    exact labelKernel_stationary hq _
  · rw [← labelKernel_matchingSchedule]
    exact fun _ _ => labelKernel_parity hq _
  have hedge : ∀ (e : Gate n) (z : Config n), |((labelKernel q (matchingBlock n) ^ T) *ᵥ f) z -
      ((labelKernel q (matchingBlock n) ^ T) *ᵥ f) (e.flip z)| ≤ 2 * (n * matchingRate q ^ T) := by
    intro e z
    refine (edge_after_layers hq hn hn10 hf T e z).trans ?_
    have hs0 : 0 ≤ ((n : ℝ) - 2) / (n - 1) / 2 :=
      div_nonneg (div_nonneg (by linarith) (by linarith)) zero_le_two
    have hs1 : ((n : ℝ) - 2) / (n - 1) / 2 ≤ matchingRate q := by
      refine le_trans ?_ hρ
      have : ((n : ℝ) - 2) / (n - 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith
    have hsT := pow_nonneg hs0 T
    have hsρ := pow_le_pow_left₀ hs0 hs1 T
    generalize (((n : ℝ) - 2) / (n - 1) / 2) ^ T = s at hsT hsρ
    generalize matchingRate q ^ T = R at hρT hsρ
    unfold edgeBound
    split_ifs
    · have h1 := abs_spinSum_sub_le z e.ne
      have h2 : (spinSum z - spin (z e.fst) - spin (z e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2 ≤ 1 :=
        (div_le_one (by nlinarith)).2 h1
      have h3 : 0 ≤ (n : ℝ) * R - (n - 1) * s := by nlinarith
      have h4 : 0 ≤ ((n : ℝ) - 1) * s := mul_nonneg (by linarith) hsT
      nlinarith
    · nlinarith
  have h := abs_sub_le_of_parity (by positivity) hedge y x hxy.symm
  refine (le_abs_self _).trans (h.trans ?_)
  have h1 : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) - 1) ^ 2 := by nlinarith
  calc (n : ℝ) / 2 * (2 * (n * matchingRate q ^ T)) = n ^ 2 * matchingRate q ^ T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hρT

/-- A perfect matching touches every site. -/
theorem everyTouched_matchSched (hn : Even n) {T : ℕ} (hT : 1 ≤ T) (σ : Fin T → Equiv.Perm (Fin n)) :
    EveryTouched (matchSched σ).get := by
  intro k
  set j := (σ ⟨0, hT⟩).symm k with hj
  have hk : σ ⟨0, hT⟩ j = k := by simp [hj]
  have hmem : ∃ e ∈ matchLayer (σ ⟨0, hT⟩), e.1.1 = k ∨ e.1.2 = k := by
    refine ⟨_, List.mem_map.2 ⟨pairOf hn j, List.mem_finRange _, rfl⟩, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h
    · left
      rw [← hk]
      exact congrArg _ (Fin.ext (by simp [pairOf]; omega))
    · right
      rw [← hk]
      exact congrArg _ (Fin.ext (by simp [pairOf]; omega))
  obtain ⟨e, he, h⟩ := hmem
  have he' : e ∈ matchSched σ :=
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he'
  exact ⟨i, h⟩

/-- **Random perfect matchings, two queries in the same direction.** -/
theorem matchingSameDirection : MatchingSameDirection := by
  classical
  intro n q _ T hq hn hn10 hT Q₁ Q₂ hQ α _ _ x
  have h := advantage_same_le_labelKernel hq (by omega) (matchingSchedule n T) Q₁ Q₂ hQ x
    (δ := 2 * ((n : ℝ) - 1) ^ 2 * matchingRate q ^ T)
    (by rw [labelKernel_matchingSchedule]; exact sum_pos_sector_sub_matching_le hq hn hn10 T)
    (by rw [labelKernel_matchingSchedule_rev hq]; exact sum_pos_sector_sub_matching_le hq hn hn10 T)
  refine h.trans (le_of_eq ?_)
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact mul_eq_zero_of_right _ (ite_eq_left (everyTouched_matchSched hn hT σ))

end StrongDesign
