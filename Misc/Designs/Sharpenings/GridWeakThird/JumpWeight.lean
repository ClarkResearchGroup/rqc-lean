import Misc.Designs.Sharpenings.GridWeakThird.Words

/-!
# The weight of a small set along the periods of the jump

`P + 1` periods, read from the last layer to the first one and back again, meet a nonempty set near `x` in at least
twice the number of conflicts that `siteLoss` counts, on every path of the set. So the weight `mwt` along the worst path
is at most `siteLoss²` (`mwt_cone_double_le`). The sum of `siteLoss` over all sites is small if `L r^(4P)` and `r^(DP)`
are small, `r = 2q/(q² + 1)`. This is `sum_sites_le`.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab mwt)

variable {q L D : ℕ}

private theorem one_lt_cast (hq : 2 ≤ q) : (1 : ℝ) < q := by
  exact_mod_cast (show 1 < q by omega)

theorem siteLoss_nonneg (hq : 2 ≤ q) (D P R : ℕ) (x : Fin (L ^ D)) : 0 ≤ siteLoss q D P R x := by
  unfold siteLoss
  exact pow_nonneg (zero_lt_eta (one_lt_cast hq)).le _

/-- `siteLoss` is at most one. -/
theorem siteLoss_le_one (hq : 2 ≤ q) (D P R : ℕ) (x : Fin (L ^ D)) : siteLoss q D P R x ≤ 1 := by
  unfold siteLoss
  exact pow_le_one₀ (zero_lt_eta (one_lt_cast hq)).le (eta_le_one (one_lt_cast hq))

private theorem isLayer_reverse {c : List (Edge (L ^ D))} (hc : IsLayer c) : IsLayer c.reverse := by
  refine ⟨List.pairwise_reverse.2 (hc.1.imp fun h => ?_), fun e he => hc.2 e (List.mem_reverse.1 he)⟩
  exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem cone_layer (S : Finset (Fin (L ^ D))) {c : List (Edge (L ^ D))} (hc : IsLayer c) (ρ : ℕ) :
    cone c (thick S ρ) ⊆ thick S (ρ + 1) := by
  have h := cone_flatten_subset (Cs := [c]) (fun c' h => by rw [List.mem_singleton.1 h]; exact hc) S ρ
  rwa [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton] at h

/-- The layers read backwards extend a set by the same distance. -/
private theorem cone_flatten_reverse (S : Finset (Fin (L ^ D))) : ∀ Cs : List (List (Edge (L ^ D))),
    (∀ c ∈ Cs, IsLayer c) → cone Cs.flatten.reverse S ⊆ thick S Cs.length
  | [], _ => by
    have h : cone (([] : List (List (Edge (L ^ D)))).flatten.reverse) S = S := rfl
    rw [h]
    exact subset_thick S _
  | c :: Cs, hC => by
    rw [List.flatten_cons, List.reverse_append, GridWeak.cone_append, List.length_cons]
    exact (cone_mono _ (cone_flatten_reverse S Cs fun c' h => hC c' (List.mem_cons_of_mem _ h))).trans
      (cone_layer S (isLayer_reverse (hC c List.mem_cons_self)) Cs.length)

private theorem thick_subset_box {x : Fin (L ^ D)} {R : ℕ} {S : Finset (Fin (L ^ D))} (hS : S ⊆ box x R) (s : ℕ) :
    thick S s ⊆ box x (R + s) := by
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_thick.1 hy
  refine GridWeak.mem_box.2 fun i => ?_
  have h1 := GridWeak.mem_box.1 (hS hz) i
  have h2 := GridWeak.mem_box.1 hyz i
  omega

/-- The bound of `mwt_grid_le` for the radius `R + s`, `s = 2 D (P + 1)`. -/
private theorem mwt_slab_le_siteLoss (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (x : Fin (L ^ D)) {R P : ℕ} (a : ℕ)
    (hL : 2 * (R + 2 * (2 * D * (P + 1))) + 2 ≤ L) {A : Finset (Fin (L ^ D))}
    (hA : A ⊆ box x (R + 2 * D * (P + 1))) :
    mwt q (slab L D σ (2 * D * a) (2 * D * (P + 1))) A ≤ siteLoss q D P (R + 2 * (2 * D * (P + 1))) x := by
  have hR : R + 2 * D * (P + 1) + 2 * D * (P + 1) = R + 2 * (2 * D * (P + 1)) := by ring
  have h := GridWeak.mwt_grid_le (q := (q : ℝ)) (one_lt_cast hq) hD hσ hpair x (ρ := R + 2 * D * (P + 1)) (P := P)
    (a := a) (by rw [hR]; exact hL) hA
  rw [hR] at h
  exact h

/-- **The weight along the jump and back.** `s = 2 D (P + 1)` is the number of layers. -/
theorem mwt_cone_double_le (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (x : Fin (L ^ D)) {R P a : ℕ} {S : Finset (Fin (L ^ D))}
    (hS : S ⊆ box x R) (hL : 2 * (R + 2 * (2 * D * (P + 1))) + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hA : A ⊆ S) :
    mwt q ((coneIn (slab L D σ (2 * D * a) (2 * D * (P + 1))) (thick S (2 * D * (P + 1)))).reverse ++
        coneIn (slab L D σ (2 * D * a) (2 * D * (P + 1))) (thick S (2 * D * (P + 1)))) A ≤
      siteLoss q D P (R + 2 * (2 * D * (P + 1))) x ^ 2 := by
  obtain ⟨Cs, hCs, hlen, hC⟩ := exists_layers_slab (L := L) σ (2 * D * a) (2 * D * (P + 1))
  have hSx : A ⊆ box x (R + 2 * D * (P + 1)) :=
    (hA.trans (subset_thick S (2 * D * (P + 1)))).trans (thick_subset_box hS _)
  have hU : thick S (2 * D * (P + 1)) ⊆ box x (R + 2 * D * (P + 1)) := thick_subset_box hS _
  -- the cone along the layers read backwards
  have hcone : cone (slab L D σ (2 * D * a) (2 * D * (P + 1))).reverse A ⊆ thick S (2 * D * (P + 1)) := by
    have h := cone_flatten_reverse S Cs hC
    rw [← hCs, hlen] at h
    exact (cone_mono _ hA).trans h
  obtain ⟨h1, h2⟩ := mwt_coneIn_reverse (q : ℝ) (slab L D σ (2 * D * a) (2 * D * (P + 1))) hcone
  -- the first pass
  have hfirst : mwt q (coneIn (slab L D σ (2 * D * a) (2 * D * (P + 1))) (thick S (2 * D * (P + 1)))).reverse A ≤
      siteLoss q D P (R + 2 * (2 * D * (P + 1))) x := by
    have hσ' := isBrickOrder_revOrder hσ
    have h3 := mwt_slab_le_siteLoss hq hD hσ' (revOrder_pair (by omega) hpair) x 0 hL hSx
    rw [slab_period hσ' 0] at h3
    rw [h1, mwt_slab_reverse (one_lt_cast hq) hσ a (P + 1) A]
    exact h3
  -- the second pass
  have hsecond : ∀ B ⊆ cone (coneIn (slab L D σ (2 * D * a) (2 * D * (P + 1)))
      (thick S (2 * D * (P + 1)))).reverse A,
      mwt q (coneIn (slab L D σ (2 * D * a) (2 * D * (P + 1))) (thick S (2 * D * (P + 1)))) B ≤
        siteLoss q D P (R + 2 * (2 * D * (P + 1))) x := fun B hB => by
    have hBU : B ⊆ thick S (2 * D * (P + 1)) := (hB.trans h2).trans hcone
    rw [mwt_coneIn (q : ℝ) (slab L D σ (2 * D * a) (2 * D * (P + 1))) hBU]
    exact mwt_slab_le_siteLoss hq hD hσ hpair x a hL (hBU.trans hU)
  refine (mwt_append_le (one_lt_cast hq) _ _ hsecond).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hfirst (siteLoss_nonneg hq D P _ x)

end StrongKDesign.GridK

end
