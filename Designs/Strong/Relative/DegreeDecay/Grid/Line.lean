import Designs.Strong.Relative.DegreeDecay.Grid.Contraction
import Designs.Strong.Relative.DegreeDecay.Matchings.LayerTwirls
import Designs.Strong.Relative.DegreeDecay.Regions

/-!
# Two layers along one line of sites

Let `s` embed a chain of `ℓ` sites into `n` sites, and let `A` be the average over two alternating layers of gates on the
edges of the chain, on operators on `t` copies of the `n` sites. After these two layers the operator is close to the
range of `rowProj` of the line, on average over the row copy `r`, up to the loss of norm in the two layers.

## Main results

* `slice_lieCommL`, `slice_regionCas`, `slice_edgeT`: fixing the values off the line turns the Casimir operator of the line
  and the averages over gates on its edges into those of a chain of `ℓ` sites;
* `hsRe_twoLayers_le`: two layers of a chain decrease the squared norm by `(1 - g) ⟨Y, Y - G Y⟩`, `g = (2 q / (q² + 1))²`;
* **`sum_hsRe_sub_rowProj_line_le`**: `∑ r, ⟨A X, A X - P r (A X)⟩ ≤ K (‖X‖² - ‖A X‖²)`, with `P r` the projection `rowProj`
  of the line and `K = lineConst q C c t` of order `(1 + t)^(1 - 2 c)`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.GridDecay

open StrongDesign hiding Experiment embedGate
open Rqc hiding Reg UG embedGate
open Rqc.Weingarten
open PathGap (Op layerTwirlL globalTwirlL overlap siteL siteR slice OutPair OutReg copiesEquiv)

/-! ## Slices -/

section Slices

variable {n ℓ q : ℕ} (s : Fin ℓ ↪ Fin n) (t : ℕ)

/-- The infinitesimal action of `U ⊗ 1` is that of `U`, tensored with the identity, after splitting off the outside sites
of all copies. -/
theorem lieActι_embedBlock_submatrix (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) :
    (lieActι t (PathGap.embedBlock s U)).submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm =
      lieActι t U ⊗ₖ (1 : Matrix (Fin t → OutReg s q) (Fin t → OutReg s q) ℂ) := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  have h1 : ∀ c, (1 : Matrix (Reg n q) (Reg n q) ℂ) ((PathGap.siteEquiv s q).symm (a c, z c))
      ((PathGap.siteEquiv s q).symm (a' c, z' c)) =
      (1 : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (a c) (a' c) * (1 : Matrix (OutReg s q) (OutReg s q) ℂ) (z c) (z' c) := fun c => by
    simp only [Matrix.one_apply, (PathGap.siteEquiv s q).symm.injective.eq_iff, Prod.mk.injEq]
    by_cases h2 : a c = a' c <;> by_cases h3 : z c = z' c <;> simp [h2, h3]
  rw [← tpowι_one (ι := OutReg s q) t]
  change ∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Reg n q) (Reg n q) ℂ) ((PathGap.siteEquiv s q).symm (a m', z m'))
      ((PathGap.siteEquiv s q).symm (a' m', z' m'))) *
        PathGap.embedBlock s U ((PathGap.siteEquiv s q).symm (a m, z m)) ((PathGap.siteEquiv s q).symm (a' m, z' m)) =
    (∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (a m') (a' m')) * U (a m) (a' m)) *
      ∏ c, (1 : Matrix (OutReg s q) (OutReg s q) ℂ) (z c) (z' c)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PathGap.embedBlock_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Finset.prod_congr rfl fun m' _ => h1 m',
    Finset.prod_mul_distrib,
    ← Finset.prod_erase_mul _ (fun c => (1 : Matrix (OutReg s q) (OutReg s q) ℂ) (z c) (z' c)) (Finset.mem_univ m)]
  ring

/-- Multiplication by `A ⊗ 1` on the left acts on each block of the second factor as multiplication by `A`. -/
theorem blk_kron_one_mul {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (A : Matrix κ κ ℂ)
    (Y : Matrix (κ × β) (κ × β) ℂ) (a b : β) : blk ((A ⊗ₖ (1 : Matrix β β ℂ)) * Y) a b = A * blk Y a b := by
  ext i j
  have h := kron_one_mul_mul_apply A 1 Y i j a b
  simp only [Matrix.one_kronecker_one, conjTranspose_one, Matrix.mul_one] at h
  exact h

/-- Multiplication by `A ⊗ 1` on the right acts on each block of the second factor as multiplication by `A`. -/
theorem blk_mul_kron_one {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (A : Matrix κ κ ℂ)
    (Y : Matrix (κ × β) (κ × β) ℂ) (a b : β) : blk (Y * (A ⊗ₖ (1 : Matrix β β ℂ))) a b = blk Y a b * A := by
  ext i j
  have h := kron_one_mul_mul_apply 1 Aᴴ Y i j a b
  simp only [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_one] at h
  exact h

/-- Slicing turns the commutator with the action of `M ⊗ 1` into the commutator with the action of `M`. -/
theorem slice_lieCommL (w : OutPair s t q) (M : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (X : Op n q t) :
    slice s t w (lieCommL t (PathGap.embedBlock s M) X) = lieCommL t M (slice s t w X) := by
  have h : (lieCommL t (PathGap.embedBlock s M) X).submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm =
      (lieActι t M ⊗ₖ (1 : Matrix (Fin t → OutReg s q) (Fin t → OutReg s q) ℂ)) *
          X.submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm -
        X.submatrix (copiesEquiv s t q).symm (copiesEquiv s t q).symm *
          (lieActι t M ⊗ₖ (1 : Matrix (Fin t → OutReg s q) (Fin t → OutReg s q) ℂ)) := by
    rw [← lieActι_embedBlock_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [PathGap.slice_apply, h, lieCommL_apply, PathGap.slice_apply, ← blk_kron_one_mul, ← blk_mul_kron_one]
  rfl

/-- **Slicing turns the Casimir operator of the image of `s` into that of the chain.** -/
theorem slice_regionCas (w : OutPair s t q) (X : Op n q t) :
    slice s t w (regionCas (splitReg (Finset.univ.map s) q) X) =
      regionCas (wholeRegion (Reg ℓ q)) (slice s t w X) := by
  have hs : ∀ a b : Reg ℓ q, embFst (splitReg (Finset.univ.map s) q)
      (Matrix.single (PathGap.blockConfEquiv s q a) (PathGap.blockConfEquiv s q b) 1) =
        PathGap.embedBlock s (Matrix.single a b 1) := fun a b => by
    rw [embFst_splitReg, PathGap.embedBlock]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single_apply, Equiv.eq_symm_apply]
  rw [regionCas_apply, regionCas_apply, map_sum, ← (PathGap.blockConfEquiv s q).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ← (PathGap.blockConfEquiv s q).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hs, hs, slice_lieCommL, slice_lieCommL, embFst_wholeRegion, embFst_wholeRegion]

/-- A gate on an edge `(s i, s (i + 1))` is the embedding of the gate on the edge `(i, i + 1)` of the chain. -/
theorem embedGate_eq_embedBlock {e : Edge n} {i : Fin (ℓ - 1)} (hL : s (siteL i) = e.1.1) (hR : s (siteR i) = e.1.2)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    StrongDesign.embedGate e u = PathGap.embedBlock s (PathGap.gateAt i u) := by
  ext x y
  have hs : ∀ j, s j ∈ Finset.univ.map s := fun j => Finset.mem_map_of_mem s (Finset.mem_univ j)
  have hcond : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) ↔
      (∀ j, j ≠ siteL i → j ≠ siteR i → x (s j) = y (s j)) ∧ ∀ k, k ∉ Finset.univ.map s → x k = y k := by
    rw [← hL, ← hR]
    constructor
    · intro h
      exact ⟨fun j h1 h2 => h (s j) (fun h' => h1 (s.injective h')) (fun h' => h2 (s.injective h')),
        fun k hk => h k (fun h' => hk (h' ▸ hs _)) (fun h' => hk (h' ▸ hs _))⟩
    · rintro ⟨h1, h2⟩ k hk1 hk2
      by_cases hk : k ∈ Finset.univ.map s
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
        exact h1 j (fun h' => hk1 (by rw [h'])) (fun h' => hk2 (by rw [h']))
      · exact h2 k hk
  rw [PathGap.embedBlock_apply']
  simp only [StrongDesign.embedGate, PathGap.gateAt, Matrix.of_apply, hcond, hL, hR, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- **Slicing turns the average over a gate on `(s i, s (i + 1))` into the average over the gate on `(i, i + 1)`.** -/
theorem slice_edgeT {e : Edge n} {i : Fin (ℓ - 1)} (hL : s (siteL i) = e.1.1) (hR : s (siteR i) = e.1.2)
    (w : OutPair s t q) (X : Op n q t) :
    slice s t w (PermSpaces.edgeT q t e X) = PathGap.edgeTwirlL q t i (slice s t w X) := by
  rw [PermSpaces.edgeT, PathGap.edgeTwirlL, groupTwirl_apply, groupTwirl_apply, PathGap.slice_mint]
  refine congrArg (mint (haarι (Fin q × Fin q))) (funext fun u => ?_)
  change slice s t w (tpowι t (StrongDesign.embedGate e _) * X * (tpowι t (StrongDesign.embedGate e _))ᴴ) = _
  rw [embedGate_eq_embedBlock s hL hR, PathGap.slice_conj]
  rfl

end Slices

/-! ## Two layers of the chain -/

section Chain

variable {ℓ q t : ℕ}

/-- The Casimir operator of the chain vanishes on the range of the global average. -/
theorem regionCas_globalTwirlL (X : Op ℓ q t) :
    regionCas (wholeRegion (Reg ℓ q)) (globalTwirlL q t ℓ X) = 0 := by
  have h : regionCopiesTwirl (t := t) (wholeRegion (Reg ℓ q)) = globalTwirlL q t ℓ :=
    LinearMap.ext fun Y => groupTwirl_eq_of_range (haarι (Reg ℓ q)) (haarι (Reg ℓ q))
      (fun u => ⟨u, congrArg (tpowι t) (embFst_wholeRegion _)⟩) (fun u => ⟨u, (congrArg (tpowι t) (embFst_wholeRegion _)).symm⟩)
      Y
  refine regionCas_of_twirl_eq ?_
  rw [h]
  exact (PathGap.isHSProjection_globalTwirlL q t ℓ).idem X

theorem globalTwirlL_layerTwirlL (p : ℕ) (X : Op ℓ q t) :
    globalTwirlL q t ℓ (layerTwirlL q t ℓ p X) = globalTwirlL q t ℓ X := by
  rw [PathGap.layerTwirlL_apply]
  exact PathGap.globalTwirl_layerTwirl q t ℓ p X

theorem layerTwirlL_globalTwirlL (p : ℕ) (X : Op ℓ q t) :
    layerTwirlL q t ℓ p (globalTwirlL q t ℓ X) = globalTwirlL q t ℓ X := by
  rw [PathGap.layerTwirlL_apply]
  exact PathGap.layerTwirl_globalTwirl q t ℓ p X

/-- Two layers in either order have norm at most `2 q / (q² + 1)` on the kernel of the global average. -/
theorem hsRe_twoLayers_ker_le (hq : 2 ≤ q) (hℓ : 2 ≤ ℓ) (m : ℕ) {Y : Op ℓ q t} (hY : globalTwirlL q t ℓ Y = 0) :
    hsRe (layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) Y))
      (layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) Y)) ≤ (2 * overlap q) ^ 2 * hsRe Y Y := by
  have h01 : ∀ Z ∈ LinearMap.ker (globalTwirlL q t ℓ), hsRe (layerTwirlL q t ℓ 0 (layerTwirlL q t ℓ 1 Z))
      (layerTwirlL q t ℓ 0 (layerTwirlL q t ℓ 1 Z)) ≤ (2 * overlap q) ^ 2 * hsRe Z Z := fun Z hZ => by
    have hZ' : PathGap.globalTwirl q t ℓ Z = 0 := LinearMap.mem_ker.1 hZ
    have h := brickworkBound_two_overlap hq hℓ t Z
    rw [hZ', sub_zero] at h
    rw [PathGap.layerTwirlL_apply, PathGap.layerTwirlL_apply]
    exact h
  have hS : ∀ p, ∀ Z ∈ LinearMap.ker (globalTwirlL q t ℓ), layerTwirlL q t ℓ p Z ∈ LinearMap.ker (globalTwirlL q t ℓ) :=
    fun p Z hZ => by rw [LinearMap.mem_ker, globalTwirlL_layerTwirlL, LinearMap.mem_ker.1 hZ]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm, show (m + 1) % 2 = 1 by omega]
    exact hsRe_comp_swap_le (PathGap.isHSProjection_layerTwirlL q t ℓ 0) (PathGap.isHSProjection_layerTwirlL q t ℓ 1)
      (hS 0) (hS 1) h01 (LinearMap.mem_ker.2 hY)
  · rw [hm, show (m + 1) % 2 = 0 by omega]
    exact h01 Y (LinearMap.mem_ker.2 hY)

/-- The constant `K = (2 C² (1 + t)^(1 - 2 c) + 2) / (1 - (2 q / (q² + 1))²)`. -/
def lineConst (q : ℕ) (C c : ℝ) (t : ℕ) : ℝ := (casConst C c t / 2 + 2) / (1 - (2 * overlap q) ^ 2)

theorem lineConst_nonneg (hq : 2 ≤ q) (C c : ℝ) (t : ℕ) : 0 ≤ lineConst q C c t :=
  div_nonneg (by linarith only [casConst_nonneg C c t]) (by linarith only [sq_two_overlap_lt_one hq])

/-- **Two layers of a chain.** With `Z = L' L Y` and the global average `G`:
`‖Z‖² ≤ ‖Y‖² - (1 - g) ⟨Y, Y - G Y⟩`, `⟨Z, Cas Z⟩ ≤ q^ℓ · 4 C² (1 + t)^(1 - 2 c) ⟨Y, Y - G Y⟩` and
`⟨Z, Z - G Z⟩ ≤ ⟨Y, Y - G Y⟩`. -/
theorem hsRe_twoLayers_le {C c : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c) (hc : 2 * c ≤ 1)
    (hℓ : 2 ≤ ℓ) (ht : t ≤ q ^ ℓ) (m : ℕ) (Y : Op ℓ q t) {Z : Op ℓ q t}
    (hZ : Z = layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) Y)) :
    hsRe Z Z ≤ hsRe Y Y - (1 - (2 * overlap q) ^ 2) * hsRe Y (Y - globalTwirlL q t ℓ Y) ∧
      hsRe Z (regionCas (wholeRegion (Reg ℓ q)) Z) ≤
        (q : ℝ) ^ ℓ * casConst C c t * hsRe Y (Y - globalTwirlL q t ℓ Y) ∧
      hsRe Z (Z - globalTwirlL q t ℓ Z) ≤ hsRe Y (Y - globalTwirlL q t ℓ Y) := by
  have hG := PathGap.isHSProjection_globalTwirlL q t ℓ
  have hL : ∀ p, IsHSProjection (layerTwirlL q t ℓ p) := fun p => PathGap.isHSProjection_layerTwirlL q t ℓ p
  set G := globalTwirlL q t ℓ with hGdef
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y - G Y := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) Y') := ⟨_, rfl⟩
  have hGY' : G Y' = 0 := by rw [hY', map_sub, hG.idem, sub_self]
  have hGZ' : G Z' = 0 := by rw [hZ', hGdef, globalTwirlL_layerTwirlL, globalTwirlL_layerTwirlL, ← hGdef, hGY']
  have hZZ : Z = Z' + G Y := by
    rw [hZ', hY', map_sub, map_sub, hGdef, layerTwirlL_globalTwirlL, layerTwirlL_globalTwirlL, ← hZ, sub_add_cancel]
  have hGZ : G Z = G Y := by rw [hZZ, map_add, hGZ', hG.idem, zero_add]
  have hYY : hsRe Y (Y - G Y) = hsRe Y' Y' := by rw [hY', hsRe_sub_proj hG]
  have h0 : hsRe Z' (G Y) = 0 := by
    rw [← hsRe_hsProjection_symm hG, hGZ']
    simp [hsRe]
  have h0' : hsRe (G Y) Z' = 0 := by rw [hsRe_symm, h0]
  have hYn : hsRe Y Y = hsRe Y' Y' + hsRe (G Y) (G Y) := by
    rw [← hYY, hsRe_sub_right, hsRe_proj_self hG]
    ring
  have hZn : hsRe Z Z = hsRe Z' Z' + hsRe (G Y) (G Y) := by
    rw [hZZ, hsRe_add_left, hsRe_add_right, hsRe_add_right, h0, h0']
    ring
  have h1 : hsRe Z' Z' ≤ (2 * overlap q) ^ 2 * hsRe Y' Y' := by
    rw [hZ']
    exact hsRe_twoLayers_ker_le hq hℓ m hGY'
  refine ⟨?_, ?_, ?_⟩
  · rw [hYY, hZn, hYn]
    linarith only [h1]
  · have e1 : regionCas (wholeRegion (Reg ℓ q)) Z = regionCas (wholeRegion (Reg ℓ q)) Z' := by
      rw [hZZ, map_add, hGdef, regionCas_globalTwirlL, add_zero]
    have e2 : hsRe (G Y) (regionCas (wholeRegion (Reg ℓ q)) Z') = 0 := by
      rw [hsRe, ← trace_regionCas, hGdef, regionCas_globalTwirlL, conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
        Complex.zero_re]
    have e3 : hsRe Z' (regionCas (wholeRegion (Reg ℓ q)) Z') =
        hsRe Y' (regionCas (wholeRegion (Reg ℓ q)) (sandwichL q ℓ m t Y')) := by
      rw [hZ', regionCas_whole_layerTwirlL, regionCas_whole_layerTwirlL, sandwichL_apply, regionCas_whole_layerTwirlL,
        regionCas_whole_layerTwirlL, regionCas_whole_layerTwirlL, hsRe_hsProjection_symm (hL _), (hL _).idem,
        hsRe_hsProjection_symm (hL _)]
    rw [e1, hZZ, hsRe_add_left, e2, add_zero, e3, hYY]
    exact hsRe_regionCas_sandwich_le hq hC h hc hℓ ht m Y'
  · have e1 : Z - G Z = Z' := by rw [hGZ, hZZ, add_sub_cancel_right]
    rw [e1, hZZ, hsRe_add_left, h0', add_zero, hYY]
    refine h1.trans (mul_le_of_le_one_left (hsRe_self_nonneg _) (sq_two_overlap_lt_one hq).le)

end Chain

/-! ## The line -/

variable {n ℓ q t : ℕ}

/-- **Two layers along a line.** Let `A` act on the slices along the line `s` as two consecutive layers of a chain of `ℓ`
sites. If `t² ≤ q^ℓ`, then `∑ r, ⟨A X, A X - P r (A X)⟩ ≤ K (‖X‖² - ‖A X‖²)`, where `P r` is the projection `rowProj` of the
line and `K = lineConst q C c t`. -/
theorem sum_hsRe_sub_rowProj_line_le {C c : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c)
    (hc : 2 * c ≤ 1) (hℓ : 2 ≤ ℓ) (ht : t ^ 2 ≤ q ^ ℓ) (m : ℕ) (s : Fin ℓ ↪ Fin n) {A : Op n q t →ₗ[ℂ] Op n q t}
    (hA : ∀ w X, slice s t w (A X) = layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) (slice s t w X)))
    (X : Op n q t) :
    ∑ r, hsRe (A X) (A X - rowProj (splitReg (Finset.univ.map s) q) r (A X)) ≤
      lineConst q C c t * (hsRe X X - hsRe (A X) (A X)) := by
  have hcard : Fintype.card (SiteReg (Finset.univ.map s) q) = q ^ ℓ := by
    rw [card_SiteReg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have ht1 : t ≤ q ^ ℓ := (Nat.le_self_pow two_ne_zero t).trans ht
  have hN0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast (by omega : 0 < q)) ℓ
  have hg : 0 < 1 - (2 * overlap q) ^ 2 := by linarith only [sq_two_overlap_lt_one hq]
  have h1 := sum_hsRe_sub_rowProj_le (splitReg (Finset.univ.map s) q) (by rw [hcard]; exact ht1) (A X)
  rw [hcard, regionCopiesTwirl_splitReg, Nat.cast_pow] at h1
  -- the forms are sums over the slices
  let D : ℝ := ∑ w : OutPair s t q, hsRe (slice s t w X) (slice s t w X - globalTwirlL q t ℓ (slice s t w X))
  have hw := fun w : OutPair s t q => hsRe_twoLayers_le hq hC h hc hℓ ht1 m (slice s t w X) (hA w X)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun w _ => by
    rw [hsRe_sub_proj (PathGap.isHSProjection_globalTwirlL q t ℓ)]
    exact hsRe_self_nonneg _
  have h2 : (1 - (2 * overlap q) ^ 2) * D ≤ hsRe X X - hsRe (A X) (A X) := by
    dsimp only [D]
    rw [← PathGap.sum_hsRe_slice s t X X, ← PathGap.sum_hsRe_slice s t (A X) (A X), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun w _ => by linarith only [(hw w).1]
  have h3 : hsRe (A X) (regionCas (splitReg (Finset.univ.map s) q) (A X)) ≤ (q : ℝ) ^ ℓ * casConst C c t * D := by
    dsimp only [D]
    rw [← PathGap.sum_hsRe_slice s t, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [slice_regionCas]
    exact (hw w).2.1
  have h4 : hsRe (A X) (A X - PathGap.regionTwirl q t (Finset.univ.map s) (A X)) ≤ D := by
    rw [← PathGap.sum_hsRe_slice s t]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [map_sub, PathGap.slice_regionTwirl]
    exact (hw w).2.2
  have h5 : 2 * (t : ℝ) * (t - 1) / (q : ℝ) ^ ℓ ≤ 2 := by
    rw [div_le_iff₀ hN0]
    have h6 : (t : ℝ) ^ 2 ≤ (q : ℝ) ^ ℓ := by exact_mod_cast ht
    nlinarith only [h6, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have h50 : 0 ≤ 2 * (t : ℝ) * (t - 1) / (q : ℝ) ^ ℓ := by
    refine div_nonneg ?_ hN0.le
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0]
      simp
    · have h6 : (1 : ℝ) ≤ t := by exact_mod_cast h0
      exact mul_nonneg (by positivity) (by linarith only [h6])
  have h7 : 1 / (2 * (q : ℝ) ^ ℓ) * hsRe (A X) (regionCas (splitReg (Finset.univ.map s) q) (A X)) ≤
      casConst C c t / 2 * D := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
  have h8 : 2 * (t : ℝ) * (t - 1) / (q : ℝ) ^ ℓ *
      hsRe (A X) (A X - PathGap.regionTwirl q t (Finset.univ.map s) (A X)) ≤ 2 * D :=
    (mul_le_mul_of_nonneg_left h4 h50).trans (mul_le_mul_of_nonneg_right h5 hD0)
  have h9 : lineConst q C c t * ((1 - (2 * overlap q) ^ 2) * D) = (casConst C c t / 2 + 2) * D := by
    rw [lineConst, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (lineConst_nonneg hq C c t)))
  rw [h9]
  linarith only [h7, h8]

end StrongKDesign.GridDecay

end
