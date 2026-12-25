import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.TwoCopies
import Designs.Weak.Relative.HigherMoments.Sweeps.FourthMoment
import Designs.Weak.Relative.HigherMoments.Sweeps.Smoothing

/-!
# The smoothing estimate for a sweep on two copies of the graph

This file verifies the hypotheses `SmoothHyp` of `Smoothing.lean` for one sweep on two copies of the graph
(`dblSweep B`), with the weight `W` of the two chains of blocks.

## Main results

* `exists_blocks`: a list with at least `b` entries is a concatenation of blocks with at least `b` and at most `2 b` entries.
* `regFam_regionCE`: the twirls of regions satisfy the hypotheses of the fourth-moment bound.
* `smoothHyp_sweep`: `SmoothHyp` for `dblSweep B`; the number `s = wS D χ γ > 1` depends only on the degree bound `D`, the
  number `χ` of layers and the gap `γ`, and `m` is any number with `4 G² k! ≤ s ^ (4 m)`, `G = glueG q k b`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

theorem exists_blocks {V : Type*} {b : ℕ} (hb : 1 ≤ b) : ∀ (m : ℕ) (l : List V), l.length ≤ m → b ≤ l.length →
    ∃ bs : List (List V), bs.flatten = l ∧ ∀ c ∈ bs, b ≤ c.length ∧ c.length ≤ 2 * b := by
  intro m
  induction m with
  | zero => intro l h1 h2; omega
  | succ m ih =>
    intro l h1 h2
    by_cases h : l.length ≤ 2 * b
    · exact ⟨[l], by simp, by simpa using ⟨h2, h⟩⟩
    · obtain ⟨bs, h3, h4⟩ := ih (l.drop b) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      refine ⟨l.take b :: bs, by rw [List.flatten_cons, h3, List.take_append_drop], fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [List.length_take]
        omega
      · exact h4 c hc

theorem regFam_regionCE {N q k b : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 1 ≤ q)
    (hb : 24 * k ^ 2 ≤ q ^ b) :
    RegFam (fun S : Finset (Fin N) => regionCE (q := q) k 0 α S) b (glueG q k b) where
  ce S := isCondExp_regionCE k 0 α S
  cp S := isCP_regionCE α S
  tw := twirlFam_twE k α hq
  one_le := one_le_glueG hq b
  enlarge B P A _ hA hX hP := hsNorm_region_le α hq hb B P A hA hX hP

/-- The fourth root of the parameter `1 + α` of the weight. -/
def wS (D χ : ℕ) (γ : ℝ) : ℝ := (1 + wα D χ γ) ^ (1 / 4 : ℝ)

theorem wS_pow {D χ : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hγ : 0 < γ) : wS D χ γ ^ 4 = 1 + wα D χ γ := by
  have := wα_pos (χ := χ) hD hγ
  rw [wS, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]
  norm_num

theorem one_lt_wS {D χ : ℕ} {γ : ℝ} (hD : 1 ≤ D) (hγ : 0 < γ) : 1 < wS D χ γ := by
  have := wα_pos (χ := χ) hD hγ
  exact Real.one_lt_rpow (by linarith) (by norm_num)

theorem chanList_one {N q : ℕ} (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge N)) :
    chanList (q := q) k 0 α l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, (isCondExp_gateCE k 0 α e).map_one, ih]

theorem un_chain {n : ℕ} (f : Fin n ↪ Fin (n + n)) (v : Fin n ≃ Fin n) (bs : List (List (Fin (n + n))))
    (h : bs.flatten = chain f v) : un ∅ (bs.map List.toFinset) = Finset.univ.map f := by
  rw [un_blocks, h, Finset.union_empty]
  ext x
  simp only [chain, List.mem_toFinset, List.mem_ofFn, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨v.symm i, by rw [Equiv.apply_symm_apply]⟩

theorem disjoint_halves (n : ℕ) : Disjoint (Finset.univ.map (inL n)) (Finset.univ.map (inR n)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hx'
  exact inL_ne_inR _ _ hj.symm

theorem union_halves (n : ℕ) : Finset.univ.map (inL n) ∪ Finset.univ.map (inR n) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.2 fun x => ?_
  rw [Finset.mem_union]
  refine Fin.addCases (fun i => Or.inl ?_) (fun i => Or.inr ?_) x
  · exact Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  · exact Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩

theorem card_preg (N q k : ℕ) : Fintype.card (PReg N q k 0 × Unit) = (q ^ N) ^ k := by
  simp [PReg, Reg]

/-- **The hypotheses of the smoothing estimate for a sweep on two copies.** -/
theorem smoothHyp_sweep {n q k : ℕ} (hq : 1 ≤ q) {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hk : 1 ≤ k)
    {D χ : ℕ} (hD : 1 ≤ D) {B : List (Edge n)} (hBD : SiteLe D B)
    (hBL : ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint)
    (VP : VPath B) {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (hb : 24 * k ^ 2 ≤ q ^ b) {m : ℕ} (hm : 1 ≤ m)
    (hmG : 4 * glueG q k b ^ 2 * k.factorial ≤ wS D χ γ ^ (4 * m)) :
    ∃ W, SmoothHyp (chanList (n := n + n) (q := q) k 0 Unit (dblSweep B)) W (wS D χ γ) m := by
  have hchL : ∀ f : Fin n ↪ Fin (n + n), (chain f VP.v).length = n := fun f => List.length_ofFn
  have hchN : ∀ f : Fin n ↪ Fin (n + n), (chain f VP.v).Nodup := fun f =>
    List.nodup_ofFn.2 (f.injective.comp VP.v.injective)
  obtain ⟨bs₁, h₁, hs₁⟩ := exists_blocks hb1 _ (chain (inL n) VP.v) le_rfl (by rw [hchL]; exact hbn)
  obtain ⟨bs₂, h₂, hs₂⟩ := exists_blocks hb1 _ (chain (inR n) VP.v) le_rfl (by rw [hchL]; exact hbn)
  have hcard : ∀ (bs : List (List (Fin (n + n)))) (f : Fin n ↪ Fin (n + n)), bs.flatten = chain f VP.v → ∀ c ∈ bs,
      c.toFinset.card = c.length := fun bs f h c hc => by
    refine List.toFinset_card_of_nodup ?_
    have h1 := hchN f
    rw [← h] at h1
    exact (List.sublist_flatten_of_mem hc).nodup h1
  have hok : ∀ (bs : List (List (Fin (n + n)))) (f : Fin n ↪ Fin (n + n)), bs.flatten = chain f VP.v →
      (∀ c ∈ bs, b ≤ c.length ∧ c.length ≤ 2 * b) → BlksOK (GoodBlk q k) bs ∧
        BlksOK (fun A => A.card ≤ 2 * b) bs := fun bs f h h' => by
    refine ⟨fun c hc => ⟨?_, ?_⟩, fun c hc => ⟨?_, ?_⟩⟩
    · rintro rfl
      have := (h' [] hc).1
      simp at this
      omega
    · show 24 * k ^ 2 ≤ q ^ c.toFinset.card
      rw [hcard bs f h c hc]
      exact hb.trans (Nat.pow_le_pow_right hq (h' c hc).1)
    · rintro rfl
      have := (h' [] hc).1
      simp at this
      omega
    · show c.toFinset.card ≤ 2 * b
      rw [hcard bs f h c hc]
      exact (h' c hc).2
  obtain ⟨g₁, l₁⟩ := hok bs₁ _ h₁ hs₁
  obtain ⟨g₂, l₂⟩ := hok bs₂ _ h₂ hs₂
  have u₁ := un_chain _ _ bs₁ h₁
  have u₂ := un_chain _ _ bs₂ h₂
  have so₂ : SiteOK ∅ bs₂.flatten := ⟨h₂ ▸ hchN _, Finset.disjoint_empty_right _⟩
  have so₁ : SiteOK (un ∅ (bs₂.map List.toFinset)) bs₁.flatten := by
    refine ⟨h₁ ▸ hchN _, ?_⟩
    have h3 := un_blocks ∅ bs₁
    rw [Finset.union_empty] at h3
    rw [← h3, u₁, u₂]
    exact disjoint_halves n
  have c₂ := blkChain_of bs₂ l₂ so₂
  have c₁ := blkChain_of bs₁ l₁ so₁
  have hα := wα_pos (χ := χ) hD hγ
  set E := twE (N := n + n) k Unit q with hE
  have tw : TwirlFam E := twirlFam_twE k Unit hq
  set T := wBlk E (1 + wα D χ γ) 1 (bs₂.map List.toFinset) with hT
  have hT1 : 1 ≤ T := le_wBlk tw (by linarith) Loc.one zero_le_one (blkChain_true c₂)
  have hW1 : 1 ≤ wBlk E (1 + wα D χ γ) T (bs₁.map List.toFinset) :=
    hT1.trans (le_wBlk tw (by linarith) (wBlk_loc tw Loc.one _) (zero_le_one.trans hT1) (blkChain_true c₁))
  refine ⟨wBlk E (1 + wα D χ γ) T (bs₁.map List.toFinset), ⟨fun X hX => posSemidef_chanList k 0 Unit _ hX,
    chanList_one k Unit _, IsSelfAdjoint.of_nonneg (zero_le_one.trans hW1), hW1, one_lt_wS hD hγ, hm,
    conj_weight_le_one k Unit hq hγ hgap hk hD hBD hBL VP bs₁ bs₂ h₁ h₂ g₁ g₂, fun y => ?_⟩⟩
  -- the fourth moment
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hβ : (1 + wα D χ γ) ^ (m + 1) = wS D χ γ ^ (4 * (m + 1)) := by rw [pow_mul, wS_pow hD hγ]
  rw [hT, wBlk_pow tw _ (blkChain_true c₂) (blkChain_true c₁) m, hβ]
  have hG1 := one_le_glueG (q := q) (k := k) hq b
  have hf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hG2 : glueG q k b ≤ glueG q k b ^ 2 := by nlinarith
  have hN : 24 * k ^ 2 ≤ q ^ (n + n) := hb.trans (Nat.pow_le_pow_right hq (by omega))
  have hd : (Fintype.card (PReg (n + n) q k 0 × Unit) : ℝ) = ((q : ℝ) ^ (n + n)) ^ k := by
    rw [card_preg]
    push_cast
    rfl
  have hd0 : (0 : ℝ) < ((q : ℝ) ^ (n + n)) ^ k := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have h := fourth_two (regFam_regionCE (N := n + n) (q := q) (k := k) (b := b) Unit hq hb)
    (fun X hX => hsNorm_le_region_empty Unit hq hX) (β := wS D χ γ ^ (4 * (m + 1)))
    (le_trans (by nlinarith) hmG) (c := 2 * k.factorial / Real.sqrt (((q : ℝ) ^ (n + n)) ^ k)) (fun y => ?_) c₂ c₁
    (by rw [u₁, u₂]; exact disjoint_halves n) (by rw [u₁, u₂]; exact union_halves n) y
  · refine h.trans ?_
    have h0 : 0 ≤ fm (wBlk E (wS D χ γ ^ (4 * (m + 1))) (wBlk E (wS D χ γ ^ (4 * (m + 1))) 1 (bs₂.map List.toFinset))
        (bs₁.map List.toFinset)) y := by
      by_contra hneg
      push Not at hneg
      have h3 : 0 < glueG q k b ^ 2 * (2 * k.factorial / Real.sqrt (((q : ℝ) ^ (n + n)) ^ k)) := by positivity
      have h4 := mul_neg_of_pos_of_neg h3 hneg
      exact absurd (hsNorm_nonneg (yᴴ * y)) (not_le.2 (lt_of_le_of_lt h h4))
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [hd, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_trans ?_ hmG) (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg (glueG q k b)) (zero_le_one.trans hf1)]
  · have h3 := hsN_univ_le (N := n + n) (q := q) (k := k) Unit hq hN (posSemidef_conjTranspose_mul_self y)
    refine Real.sqrt_le_iff.2 ⟨by have := hsN_nonneg y; positivity, h3.trans ?_⟩
    have h4 : (yᴴ * y).trace.re = hsN y := rfl
    rw [h4, mul_pow, div_pow, Real.sq_sqrt hd0.le]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hd0.le) (sq_nonneg _)
    nlinarith

end IntervalProj

end StrongKDesign

end
