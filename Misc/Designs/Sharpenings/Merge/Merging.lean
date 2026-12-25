import Designs.Strong.Relative.Matchings.RegionTwirls
import Designs.Weak.Relative.HigherMoments.Merging.PathPair
import Misc.Designs.Sharpenings.Merge.Statement

/-!
# A gate between two blocks merges them with weight at least `1 - f`, `f < 1/2`: proof

## Main results

* `Rqc.ProdSqLe.merge`: three projections `p`, `e`, `f` with `p f = f p`. Let `G` be the projection onto
  `ran p ∩ ran e` and `Y` the one onto `ran e ∩ ran f`. If `‖p e − G‖² ≤ A` and `‖f e − Y‖² ≤ B`, then
  `‖e v‖² ≤ (A + B) ‖v‖²` for all `v ∈ ran p ∩ ran f` that are orthogonal to `ran p ∩ ran e ∩ ran f`.
* `mergingBound`: the proof of `MergingBound`.

## Proof

*Three projections.* `v` is orthogonal to the kernel of `(1 − p) + (1 − f) + (1 − e)`, so `v = a + b + c` with
`a = (1 − p) x`, `b = (1 − f) x`, `c = (1 − e) x` for one vector `x`. Then `re ⟨a, b⟩ ≥ 0`, because `p` and `f` commute,
and `re ⟨a, c⟩ ≥ −√A ‖a‖ ‖c‖`, `re ⟨b, c⟩ ≥ −√B ‖b‖ ‖c‖`. So `‖v‖² ≥ (1 − A − B) ‖c‖²`. On the other hand
`‖v‖² = re ⟨v, c⟩ = re ⟨(1 − e) v, c⟩ ≤ ‖(1 − e) v‖ ‖c‖`. The two inequalities give `‖(1 − e) v‖² ≥ (1 − A − B) ‖v‖²`.

*Twirls.* Here `p`, `f` are the twirls of the blocks and `e` is the one of the gate. The numbers `A` and `B` are the
norms of a gate against a block that it touches in one site (`BlockSq` for `(1, 1, l)`): at most `1 / (q² + 1)`, except
for qubits and a block of two sites, where the bound is `1/4`. Two blocks of two qubits are a path of four sites, for
which the brickwork norm gives `8/25`.
-/

open Matrix Finset

noncomputable section

namespace Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- If `‖Q P − G‖ ≤ η` for two projections `P`, `Q` that fix the range of `G`, then
`re ⟨(1 − P) z, (1 − Q) z⟩ ≥ −η ‖(1 − P) z‖ ‖(1 − Q) z‖`. -/
theorem symProj_inner_sub_ge {P Q G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (hQ : Q.IsSymmetricProjection)
    (hG : G.IsSymmetricProjection) (hPG : ∀ x, P (G x) = G x) (hQG : ∀ x, Q (G x) = G x) {η : ℝ} (hη : 0 ≤ η)
    (hle : ∀ x, ‖Q (P x) - G x‖ ≤ η * ‖x‖) (z : V) :
    -(η * (‖z - P z‖ * ‖z - Q z‖)) ≤ (inner ℂ (z - P z) (z - Q z)).re := by
  -- `s` is the part of `z` in the common kernel
  obtain ⟨s, hs, k, hk, hsk⟩ := (LinearMap.ker P ⊓ LinearMap.ker Q).exists_add_mem_mem_orthogonal z
  obtain ⟨hsP, hsQ⟩ := Submodule.mem_inf.1 hs
  rw [LinearMap.mem_ker] at hsP hsQ
  have orth : ∀ w, P w = 0 → Q w = 0 → inner ℂ w k = 0 := fun w h₁ h₂ => hk w (Submodule.mem_inf.2 ⟨h₁, h₂⟩)
  obtain ⟨a, ha⟩ : ∃ a, a = k - P k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k - Q k := ⟨_, rfl⟩
  have e1 : z - P z = s + a := by rw [hsk, map_add, hsP, ha]; abel
  have e2 : z - Q z = s + b := by rw [hsk, map_add, hsQ, hb]; abel
  have hPa : ∀ w, P w = 0 → Q w = 0 → inner ℂ w a = 0 := fun w h₁ h₂ => by
    rw [ha, inner_sub_right, orth w h₁ h₂, ← hP.isSymmetric, h₁, inner_zero_left, sub_zero]
  have hsb : inner ℂ s b = 0 := by
    rw [hb, inner_sub_right, orth s hsP hsQ, ← hQ.isSymmetric, hsQ, inner_zero_left, sub_zero]
  have hQb : Q b = 0 := by rw [hb, map_sub, symProj_idem hQ, sub_self]
  have h1 := symProj_norm_sub_le_of_ker hP hQ hG hPG hQG hη hle
    (by rw [ha, map_sub, symProj_idem hP, sub_self] : P a = 0) hPa
  have h2 : -(η * (‖a‖ * ‖b‖)) ≤ (inner ℂ a b).re := by
    have e : inner ℂ a b = inner ℂ (a - Q a) b := by
      rw [inner_sub_left, hQ.isSymmetric, hQb, inner_zero_right, sub_zero]
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (inner ℂ (a - Q a) b))).1
    have h4 := (norm_inner_le_norm (𝕜 := ℂ) (a - Q a) b).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg b))
    rw [e]
    linarith only [h3, h4]
  have grow : ∀ y : V, inner ℂ s y = 0 → ‖y‖ ≤ ‖s + y‖ := fun y hy => by
    have h := norm_add_sq (𝕜 := ℂ) s y
    rw [hy, map_zero, mul_zero, add_zero] at h
    exact le_of_sq_le_sq (by linarith only [h, sq_nonneg ‖s‖]) (norm_nonneg _)
  have h5 : (inner ℂ (s + a) (s + b)).re = ‖s‖ ^ 2 + (inner ℂ a b).re := by
    have e : (inner ℂ s s).re = ‖s‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) s
    rw [inner_add_left, inner_add_right, inner_add_right, hsb, inner_eq_zero_symm.1 (hPa s hsP hsQ), add_zero,
      zero_add, Complex.add_re, e]
  rw [e1, e2, h5]
  have h6 := mul_le_mul_of_nonneg_left
    (mul_le_mul (grow a (hPa s hsP hsQ)) (grow b hsb) (norm_nonneg b) (norm_nonneg _)) hη
  linarith only [h2, h6, sq_nonneg ‖s‖]

/-- **Three projections, two of which commute.** Let `p f = f p`, let `G` project onto `ran p ∩ ran e` and `Y` onto
`ran e ∩ ran f`, with `‖p e − G‖² ≤ A` and `‖f e − Y‖² ≤ B`. If `v` is fixed by `p` and `f` and orthogonal to the
vectors that all three fix, then `‖e v‖² ≤ (A + B) ‖v‖²`. -/
theorem ProdSqLe.merge {p e f G Y F : V →ₗ[ℂ] V} {A B : ℝ} (hp : p.IsSymmetricProjection)
    (he : e.IsSymmetricProjection) (hf : f.IsSymmetricProjection) (hG : G.IsSymmetricProjection)
    (hY : Y.IsSymmetricProjection) (hF : F.IsSymmetricProjection) (hpf : ∀ x, p (f x) = f (p x))
    (hpG : ∀ x, p (G x) = G x) (heG : ∀ x, e (G x) = G x) (hfY : ∀ x, f (Y x) = Y x) (heY : ∀ x, e (Y x) = Y x)
    (hpF : ∀ x, p (F x) = F x) (heF : ∀ x, e (F x) = F x) (hfF : ∀ x, f (F x) = F x)
    (hfix : ∀ x, p x = x → e x = x → f x = x → F x = x) (hA : ProdSqLe p e G A) (hB : ProdSqLe f e Y B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) {v : V} (hpv : p v = v) (hfv : f v = v) (hFv : F v = 0) :
    ‖e v‖ ^ 2 ≤ (A + B) * ‖v‖ ^ 2 := by
  -- `v = (1 − e) x + (1 − p) x + (1 − f) x`
  obtain ⟨x, hx⟩ : ∃ x, v = x - e x + (x - p x) + (x - f x) := by
    have hP : ∀ i, (![e, p, f] i).IsSymmetricProjection := by
      intro i; fin_cases i
      exacts [he, hp, hf]
    have hH : ∀ x, complSum ![e, p, f] x = x - e x + (x - p x) + (x - f x) := fun x => by
      rw [complSum_apply, Fin.sum_univ_three]; rfl
    obtain ⟨_, ⟨x, rfl⟩, k, hk, hsk⟩ :=
      (LinearMap.range (complSum ![e, p, f])).exists_add_mem_mem_orthogonal v
    have hk0 : complSum ![e, p, f] k = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← (complSum_isPositive hP).isSymmetric]
      exact hk _ ⟨_, rfl⟩
    have hFk := hfix k (fixed_of_complSum_eq_zero hP hk0 1) (fixed_of_complSum_eq_zero hP hk0 0)
      (fixed_of_complSum_eq_zero hP hk0 2)
    have z : ∀ {P : V →ₗ[ℂ] V}, P.IsSymmetricProjection → (∀ x, P (F x) = F x) → F (x - P x) = 0 := fun hP h => by
      rw [map_sub, symProj_comp_eq_of_fixed hP hF fun y hy => by rw [← hy, h], sub_self]
    have hk1 : k = 0 := by
      rw [← hFk, ← hFv, hsk, map_add, hH, map_add, map_add, z he heF, z hp hpF, z hf hfF, add_zero, add_zero, zero_add]
    exact ⟨x, by rw [hsk, hk1, add_zero, hH]⟩
  have root : ∀ {P G : V →ₗ[ℂ] V} {c : ℝ}, 0 ≤ c → ProdSqLe P e G c → ∀ x, ‖P (e x) - G x‖ ≤ Real.sqrt c * ‖x‖ :=
    fun hc h x => le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hc]; exact h x) (by positivity)
  have h1 := symProj_inner_sub_ge he hp hG heG hpG (Real.sqrt_nonneg A) (root hA0 hA) x
  have h2 := symProj_inner_sub_ge he hf hY heY hfY (Real.sqrt_nonneg B) (root hB0 hB) x
  have h3 := symProj_inner_sub_nonneg_of_comm hp hf hpf x
  have kill : ∀ {P : V →ₗ[ℂ] V}, P.IsSymmetricProjection → ∀ w, inner ℂ (P w) (x - P x) = 0 := fun hP w => by
    rw [hP.isSymmetric, map_sub, symProj_idem hP, sub_self, inner_zero_right]
  have h4 : ‖v‖ ^ 2 ≤ ‖v - e v‖ * ‖x - e x‖ := by
    have e1 : inner ℂ v v = inner ℂ (v - e v) (x - e x) := by
      nth_rewrite 2 [hx]
      have k1 := kill hp v
      have k2 := kill hf v
      rw [hpv] at k1
      rw [hfv] at k2
      rw [inner_add_right, inner_add_right, k1, k2, add_zero, add_zero, inner_sub_left, kill he, sub_zero]
    have e2 : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← e2, e1]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have h5 : (1 - A - B) * ‖x - e x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have k1 : ‖v‖ ^ 2 = ‖x - e x‖ ^ 2 + 2 * (inner ℂ (x - e x) (x - p x)).re + ‖x - p x‖ ^ 2 +
        2 * ((inner ℂ (x - e x) (x - f x)).re + (inner ℂ (x - p x) (x - f x)).re) + ‖x - f x‖ ^ 2 := by
      have a1 := norm_add_sq (𝕜 := ℂ) (x - e x + (x - p x)) (x - f x)
      have a2 := norm_add_sq (𝕜 := ℂ) (x - e x) (x - p x)
      rw [← hx, inner_add_left, a2] at a1
      exact a1
    have sA := Real.sq_sqrt hA0
    have sB := Real.sq_sqrt hB0
    generalize Real.sqrt A = α at *
    generalize Real.sqrt B = β at *
    have k2 := sq_nonneg (‖x - p x‖ - α * ‖x - e x‖)
    have k3 := sq_nonneg (‖x - f x‖ - β * ‖x - e x‖)
    rw [k1, ← sA, ← sB]
    linarith only [h1, h2, h3, k2, k3]
  have h6 : (1 - A - B) * ‖v‖ ^ 2 ≤ ‖v - e v‖ ^ 2 := by
    rcases le_total (1 - A - B) 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)).trans (sq_nonneg _)
    rcases (sq_nonneg ‖v‖).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact sq_nonneg _
    refine le_of_mul_le_mul_right ?_ h0
    calc (1 - A - B) * ‖v‖ ^ 2 * ‖v‖ ^ 2 = (1 - A - B) * (‖v‖ ^ 2) ^ 2 := by ring
      _ ≤ (1 - A - B) * (‖v - e v‖ * ‖x - e x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h4 2) hc
      _ = ‖v - e v‖ ^ 2 * ((1 - A - B) * ‖x - e x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  rw [symProj_norm_sq_sub he] at h6
  linarith only [h6]

end Rqc

namespace StrongKDesign

open Rqc StrongDesign

section Sets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V} (h : RegionProj P)
include h

/-- A gate `{x, y}` against a block `A` that contains `x` and not `y`, from the bound for blocks of sizes
`(1, 1, |A| − 1)`. For a block of one site nothing is needed. -/
theorem RegionProj.corner {A : Finset ι} {x y : ι} {c : ℝ} (hx : x ∈ A) (hy : y ∉ A) (hc0 : 0 ≤ c)
    (hc : 2 ≤ #A → BlockSq P 1 1 (#A - 1) c) : ProdSqLe (P A) (P {x, y}) (P (insert y A)) c := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  rcases Nat.lt_or_ge #A 2 with h1 | h2
  · obtain ⟨z, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h1) (card_pos.2 ⟨x, hx⟩))
    obtain rfl := mem_singleton.1 hx
    intro v
    rw [h.fix (by simp), pair_comm, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity
  · have k := hc h2 {y} {x} (A.erase x) (disjoint_singleton.2 hxy.symm)
      (disjoint_singleton_left.2 fun h => hy (mem_of_mem_erase h)) (disjoint_singleton_left.2 (notMem_erase x A))
      (card_singleton y) (card_singleton x) (card_erase_of_mem hx)
    rw [union_assoc, ← insert_eq, ← insert_eq, ← insert_eq, insert_erase hx, pair_comm] at k
    exact k.symm hc0 (h.proj _) (h.proj _) (h.proj _)

/-- **A gate between two blocks**, for projections with the rules of the twirls: the contraction factor is the sum of
the two factors of the gate against one block. -/
theorem RegionProj.merge [FiniteDimensional ℂ V] {A B : Finset ι} {x y : ι} {a b : ℝ} (hAB : Disjoint A B)
    (hx : x ∈ A) (hy : y ∈ B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : 2 ≤ #A → BlockSq P 1 1 (#A - 1) a)
    (hb : 2 ≤ #B → BlockSq P 1 1 (#B - 1) b) {v : V} (hA : P A v = v) (hB : P B v = v) (h0 : P (A ∪ B) v = 0) :
    ‖P {x, y} v‖ ^ 2 ≤ (a + b) * ‖v‖ ^ 2 := by
  have kA := h.corner hx (Finset.disjoint_right.1 hAB hy) ha0 ha
  have kB := h.corner hy (Finset.disjoint_left.1 hAB hx) hb0 hb
  rw [pair_comm] at kB
  have hxy : ({x, y} : Finset ι) ⊆ A ∪ B :=
    insert_subset (mem_union_left _ hx) (singleton_subset_iff.2 (mem_union_right _ hy))
  refine ProdSqLe.merge (h.proj _) (h.proj _) (h.proj _) (h.proj _) (h.proj _) (h.proj _) (h.comm hAB)
    (h.fix (subset_insert _ _)) (h.fix (insert_subset (mem_insert_of_mem hx) (by simp)))
    (h.fix (subset_insert _ _)) (h.fix (insert_subset (mem_insert_self _ _) (by simp [hy])))
    (h.fix subset_union_left) (h.fix hxy) (h.fix subset_union_right) (fun w h1 h2 h3 => ?_) kA kB ha0 hb0 hA hB h0
  have k1 := h.union ⟨x, by simp [hx]⟩ w h1 h2
  have k2 := h.union ⟨y, by simp [hy]⟩ w k1 h3
  rwa [union_right_comm, union_eq_left.2 hxy] at k2

end Sets

theorem mergeLoss_nonneg (q : ℕ) : 0 ≤ mergeLoss q := by
  unfold mergeLoss; split_ifs <;> positivity

theorem mergeLoss_le {q : ℕ} (hq : 2 ≤ q) : mergeLoss q ≤ 9 / 20 := by
  unfold mergeLoss
  split_ifs with h
  · exact le_rfl
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h3]

/-- **The merging bound**: the proof of `MergingBound`. -/
theorem mergingBound : MergingBound := by
  intro n q t α _ _ A B e hq hAB h₁ h₂ V hA hB h0
  rw [sub_sub_cancel]
  have hP := regionProj_regionOp (n := n) (q := q) t 0 α hq
  -- the bound from the two blocks separately
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (2 ≤ #A → BlockSq (regionOp (q := q) t 0 α) 1 1 (#A - 1) a) →
      (2 ≤ #B → BlockSq (regionOp (q := q) t 0 α) 1 1 (#B - 1) b) → a + b ≤ mergeLoss q →
      hsN (gateCE t 0 α e V) ≤ mergeLoss q * hsN V := fun a b ha0 hb0 ha hb hab => by
    have k := hP.merge (v := vecE V) hAB h₁ h₂ ha0 hb0 ha hb (by rw [regionOp_vecE, hA]) (by rw [regionOp_vecE, hB])
      (by rw [regionOp_vecE, h0, map_zero])
    rw [regionOp_vecE, norm_sq_vecE, norm_sq_vecE] at k
    rw [gateCE_eq_regionCE_pair]
    exact k.trans (mul_le_mul_of_nonneg_right hab (hsN_nonneg V))
  rcases hq.eq_or_lt with rfl | h3
  · have hbd := blockBounds_regionOp_qubit (n := n) t 0 α
    have half : ∀ l, 2 ≤ l → BlockSq (regionOp (n := n) (q := 2) t 0 α) 1 1 (l - 1) (1 / 4) := fun l hl =>
      (hbd.corner_half (l - 1) (by omega)).mono (by norm_num)
    have fifth : ∀ l, l ≠ 2 → 2 ≤ l → BlockSq (regionOp (n := n) (q := 2) t 0 α) 1 1 (l - 1) (1 / 5) := fun l h2 hl =>
      (hbd.corner (l - 1) (by omega)).mono (by norm_num)
    have hf : mergeLoss 2 = 9 / 20 := ite_eq_left rfl
    by_cases hA2 : #A = 2
    · by_cases hB2 : #B = 2
      · have h4 : PathGap.BrickworkBound 2 (t + 0) (#A + #B) (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) := by
          rw [hA2, hB2]
          exact PathGap.Qubit.brickworkBound_two_four (t + 0)
        refine (hsN_gateCE_le_of_brickworkBound α hAB h₁ h₂ h4 hA hB h0).trans
          (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg V))
        rw [hf, Nat.cast_ofNat, Real.cos_pi_div_four, mul_pow, div_pow √2, Real.sq_sqrt zero_le_two]
        norm_num
      · exact key (1 / 4) (1 / 5) (by norm_num) (by norm_num) (half _) (fifth _ hB2) (by rw [hf]; norm_num)
    · exact key (1 / 5) (1 / 4) (by norm_num) (by norm_num) (fifth _ hA2) (half _) (by rw [hf]; norm_num)
  · have hbd := blockBounds_regionOp (n := n) (q := q) t 0 α h3
    have hc : ∀ l, 2 ≤ l → BlockSq (regionOp (n := n) (q := q) t 0 α) 1 1 (l - 1) (1 / ((q : ℝ) ^ 2 + 1)) :=
      fun l hl => hbd.corner (l - 1) (by omega)
    refine key _ _ (by positivity) (by positivity) (hc _) (hc _) (le_of_eq ?_)
    rw [mergeLoss, ite_eq_right (by omega)]
    ring

end StrongKDesign

end
