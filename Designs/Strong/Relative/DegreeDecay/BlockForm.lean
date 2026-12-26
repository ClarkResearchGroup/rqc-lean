import Designs.Strong.Relative.DegreeDecay.Regions
import RqcLean.Matrix.Projections.EvenOddChain
import RqcLean.Matrix.Projections.TwoLayers

/-!
# The quadratic form of a block on traceless operators

For an interval `[a, b)` of the chain with `N = q^(b - a)` configurations let `D` be
`(Casimir operator) / (2 N) + (2 j (j - 1) / N) (1 - F)`, with `F` the Haar average over the interval (`blockForm`).

## Main results

* `trace_blockForm`, `hsRe_blockForm_nonneg`, `blockForm_edgeTwirlL_comm`: `D` is symmetric, nonnegative, and commutes
  with the averages over the edges inside the interval and disjoint from it;
* `intervalRowProj`, `hsRe_intervalRowProj_sub_le`, `intervalRowProj_fixed_of_blocks`: the projection `rowProj` of an
  interval, the estimate for two overlapping intervals, and the common fixed points of the projections of the unions of
  two neighbouring blocks;
* **`half_hsRe_le_sum_rowProj`**: for one row copy, a traceless `X` satisfies `(1/2) ⟨X, X⟩ ≤ ∑_i ⟨X, X - L_i X⟩`, where
  `L_i` is the projection `rowProj` of the union of the blocks `i` and `i + 1`;
* **`half_mul_hsRe_le_sum_blockForm`**: `(j/2) ⟨X, X⟩ ≤ ∑_i ⟨X, D_i X⟩` for traceless `X` on `j` copies.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL)

variable {n q j m : ℕ} {start : ℕ → ℕ}

/-- `(Casimir operator of [a, b)) / (2 N) + (2 j (j - 1) / N) (1 - F)`, with `N = q^(b - a)` and `F` the Haar average
over the interval. -/
def blockForm (q j n a b : ℕ) : Op n q j →ₗ[ℂ] Op n q j :=
  ((1 / (2 * (q : ℝ) ^ (b - a)) : ℝ) : ℂ) • regionCas (splitReg (chainInterval n a b) q) +
    ((2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (b - a) : ℝ) : ℂ) •
      (LinearMap.id - PathGap.regionTwirl q j (chainInterval n a b))

theorem blockForm_apply (q j n a b : ℕ) (X : Op n q j) : blockForm q j n a b X =
    ((1 / (2 * (q : ℝ) ^ (b - a)) : ℝ) : ℂ) • regionCas (splitReg (chainInterval n a b) q) X +
      ((2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (b - a) : ℝ) : ℂ) •
        (X - PathGap.regionTwirl q j (chainInterval n a b) X) := rfl

theorem trace_blockForm (q j n a b : ℕ) (X Y : Op n q j) :
    ((blockForm q j n a b X)ᴴ * Y).trace = (Xᴴ * blockForm q j n a b Y).trace := by
  have h1 := trace_regionCas (splitReg (chainInterval n a b) q) X Y
  have h2 := (PathGap.isHSProjection_regionTwirl q j (chainInterval n a b)).trace_symm X Y
  rw [blockForm_apply, blockForm_apply]
  generalize (1 / (2 * (q : ℝ) ^ (b - a)) : ℝ) = c
  generalize (2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (b - a) : ℝ) = c'
  generalize regionCas (splitReg (chainInterval n a b) q) X = X₁ at h1 ⊢
  generalize regionCas (splitReg (chainInterval n a b) q) Y = Y₁ at h1 ⊢
  generalize PathGap.regionTwirl q j (chainInterval n a b) X = X₂ at h2 ⊢
  generalize PathGap.regionTwirl q j (chainInterval n a b) Y = Y₂ at h2 ⊢
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, h1, h2]

theorem hsRe_blockForm (q j n a b : ℕ) (X : Op n q j) : hsRe X (blockForm q j n a b X) =
    1 / (2 * (q : ℝ) ^ (b - a)) * hsRe X (regionCas (splitReg (chainInterval n a b) q) X) +
      2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (b - a) * hsRe X (X - PathGap.regionTwirl q j (chainInterval n a b) X) := by
  rw [blockForm_apply, hsRe_add_right, hsRe_smul_right, hsRe_smul_right]

theorem hsRe_blockForm_nonneg (q j n a b : ℕ) (X : Op n q j) : 0 ≤ hsRe X (blockForm q j n a b X) := by
  have hj : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.2 (Nat.one_le_cast.2 hj))
  have h1 := hsRe_regionCas_nonneg (splitReg (chainInterval n a b) q) X
  have h2 : 0 ≤ hsRe X (X - PathGap.regionTwirl q j (chainInterval n a b) X) := by
    rw [hsRe_sub_proj (PathGap.isHSProjection_regionTwirl q j (chainInterval n a b))]
    exact hsRe_self_nonneg _
  have hN : 0 ≤ (q : ℝ) ^ (b - a) := pow_nonneg (Nat.cast_nonneg q) _
  rw [hsRe_blockForm, mul_assoc 2]
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hN)) h1)
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hj) hN) h2)

theorem blockForm_edgeTwirlL_comm {a b : ℕ} (hb : b ≤ n) {e : Fin (n - 1)}
    (he : (a ≤ e.1 ∧ e.1 + 1 < b) ∨ e.1 + 1 < a ∨ b ≤ e.1) (X : Op n q j) :
    blockForm q j n a b (edgeTwirlL q j e X) = edgeTwirlL q j e (blockForm q j n a b X) := by
  simp only [blockForm_apply, map_add, map_smul, map_sub, regionCas_edgeTwirlL_comm hb he,
    edgeTwirlL_regionTwirl_comm hb he]

/-! ### One row copy -/

/-- The projection `rowProj` of the sites `[a, b)` and the row copy `r`. -/
def intervalRowProj (q n a b : ℕ) (r : Fin j) : Op n q j →ₗ[ℂ] Op n q j :=
  rowProj (splitReg (chainInterval n a b) q) r

theorem isHSProjection_intervalRowProj (q n a b : ℕ) (r : Fin j) : IsHSProjection (intervalRowProj q n a b r) :=
  isHSProjection_rowProj _ r

theorem intervalRowProj_comm {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) (r : Fin j) (X : Op n q j) :
    intervalRowProj q n a b r (intervalRowProj q n c d r X) =
      intervalRowProj q n c d r (intervalRowProj q n a b r X) := by
  rcases h with h | h
  · exact rowProj_sites_comm (disjoint_chainInterval h) r X
  · exact (rowProj_sites_comm (disjoint_chainInterval h) r X).symm

/-- The projection of an interval fixes the range of the projection of a longer interval. -/
theorem intervalRowProj_comp {a b c d : ℕ} (h1 : c ≤ a) (h2 : b ≤ d) (r : Fin j) (X : Op n q j) :
    intervalRowProj q n a b r (intervalRowProj q n c d r X) = intervalRowProj q n c d r X := by
  refine rowProj_comp_subset (fun k hk => ?_) r X
  rw [mem_chainInterval] at hk ⊢
  omega

theorem intervalRowProj_eq_zero (r : Fin j) {X : Op n q j} (hX : IsTracelessR X) : intervalRowProj q n 0 n r X = 0 := by
  have h : chainInterval n 0 n = Finset.univ := by
    ext k
    simp [mem_chainInterval]
  rw [intervalRowProj, h]
  exact rowProj_univ_eq_zero r hX

/-- **Two overlapping intervals.** For `a ≤ b ≤ c ≤ d ≤ n`, if `[b, c)` has at least `32` configurations, and `[a, c)`
and `[b, d)` have at least `32 j`, then the product of the projections of `[a, c)` and `[b, d)` is within `1 / 4` of the
projection of `[a, d)`. -/
theorem hsRe_intervalRowProj_sub_le {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ n)
    (h1 : 32 ≤ q ^ (c - b)) (h2 : 32 * j ≤ q ^ (c - a)) (h3 : 32 * j ≤ q ^ (d - b)) (r : Fin j) (X : Op n q j) :
    hsRe (intervalRowProj q n b d r (intervalRowProj q n a c r X) - intervalRowProj q n a d r X)
      (intervalRowProj q n b d r (intervalRowProj q n a c r X) - intervalRowProj q n a d r X) ≤
        (1 / 4) ^ 2 * hsRe X X := by
  have h := hsRe_rowProj_sites_sub_le (q := q) (disjoint_chainInterval (n := n) (a := a) (d := c) (le_refl b))
    (disjoint_chainInterval (n := n) (a := b) (d := d) (le_refl c)) (disjoint_chainInterval (n := n) hbc)
    (by rwa [card_chainInterval (hcd.trans hd)])
    (by rwa [chainInterval_union hab hbc, card_chainInterval (hcd.trans hd)])
    (by rwa [chainInterval_union hbc hcd, card_chainInterval hd]) r X
  rwa [chainInterval_union hab hbc, chainInterval_union hbc hcd, chainInterval_union (hab.trans hbc) hcd] at h

/-- An operator that is fixed by the projections of the unions of two neighbouring blocks is fixed by the projection of
all sites. -/
theorem intervalRowProj_fixed_of_blocks (hst : StrictMono start) (h0 : start 0 = 0) (hend : start m = n) (hm : 2 ≤ m)
    (hB : ∀ i < m, 32 ≤ q ^ (start (i + 1) - start i))
    (hI : ∀ i, i + 1 < m → 32 * j ≤ q ^ (start (i + 2) - start i)) (r : Fin j) {X : Op n q j}
    (hX : ∀ i, i + 1 < m → intervalRowProj q n (start i) (start (i + 2)) r X = X) :
    intervalRowProj q n 0 n r X = X := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    have h1 := hB 0 (by omega)
    have h2 : q ^ (start (0 + 1) - start 0) ≤ 1 := pow_le_one₀ (Nat.zero_le q) (by omega)
    omega
  have hle : ∀ {i k : ℕ}, i ≤ k → start i ≤ start k := fun h => hst.monotone h
  have hen : ∀ {i : ℕ}, i ≤ m → start i ≤ n := fun h => (hle h).trans_eq hend
  have h := hs_fixed_of_chain (m := m - 2) (P := fun i => intervalRowProj q n (start i) (start (i + 2)) r)
    (R := fun i => intervalRowProj q n 0 (start (i + 2)) r) (η := 1 / 4)
    (fun i _ => (isHSProjection_intervalRowProj q n 0 (start (i + 2)) r).idem)
    (fun Y hY => by simpa only [h0] using hY)
    (fun i _ Y => intervalRowProj_comp le_rfl (hle (by omega)) r Y)
    (fun i _ Y => intervalRowProj_comp (Nat.zero_le _) le_rfl r Y) (by norm_num) (by norm_num)
    (fun i hi Y => hsRe_intervalRowProj_sub_le (Nat.zero_le _) (hle (by omega)) (hle (by omega)) (hen (by omega))
      (hB (i + 1) (by omega))
      ((hI i (by omega)).trans (Nat.pow_le_pow_right hq (Nat.sub_le_sub_left (Nat.zero_le _) _)))
      (hI (i + 1) (by omega)) r Y)
    (X := X) (fun i hi => hX i (by omega))
  rwa [Nat.sub_add_cancel hm, hend] at h

/-- **One row copy.** Blocks with at least `32` configurations, unions of two neighbours with at least `32 j`. -/
theorem half_hsRe_le_sum_rowProj (hst : StrictMono start) (h0 : start 0 = 0) (hend : start m = n) (hm : 2 ≤ m)
    (hB : ∀ i < m, 32 ≤ q ^ (start (i + 1) - start i))
    (hI : ∀ i, i + 1 < m → 32 * j ≤ q ^ (start (i + 2) - start i)) (r : Fin j) {X : Op n q j} (hX : IsTracelessR X) :
    1 / 2 * hsRe X X ≤ ∑ i : Fin (m - 1),
      hsRe X (X - rowProj (splitReg (chainInterval n (start i.1) (start (i.1 + 2))) q) r X) := by
  have hle : ∀ {i k : ℕ}, i ≤ k → start i ≤ start k := fun h => hst.monotone h
  have hen : ∀ {i : ℕ}, i ≤ m → start i ≤ n := fun h => (hle h).trans_eq hend
  obtain ⟨E, hEdef⟩ : ∃ E : Fin (m - 1) → Op n q j →ₗ[ℂ] Op n q j,
      ∀ i, E i = intervalRowProj q n (start i.1) (start (i.1 + 2)) r := ⟨_, fun _ => rfl⟩
  have hE : ∀ i, IsHSProjection (E i) := fun i => by
    rw [hEdef]
    exact isHSProjection_intervalRowProj _ _ _ _ r
  have hcomm : ∀ i k : Fin (m - 1), i.1 + 1 < k.1 → ∀ Y, E i (E k Y) = E k (E i Y) := fun i k hik Y => by
    rw [hEdef, hEdef]
    exact intervalRowProj_comm (Or.inl (hle (by omega))) r Y
  have hpar : ∀ i k : Fin (m - 1), i.1 % 2 = k.1 % 2 → ∀ Y, E i (E k Y) = E k (E i Y) := fun i k hik Y => by
    rcases lt_trichotomy i.1 k.1 with h | h | h
    · exact hcomm i k (by omega) Y
    · rw [Fin.ext h]
    · exact (hcomm k i (by omega) Y).symm
  -- the products of the projections with even index and of those with odd index
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Op n q j →ₗ[ℂ] Op n q j,
      ∀ p, A p = listComp E ((List.finRange (m - 1)).filter fun i => i.1 % 2 = p) := ⟨_, fun _ => rfl⟩
  have hc : ∀ p, ∀ i ∈ (List.finRange (m - 1)).filter (fun i => i.1 % 2 = p),
      ∀ k ∈ (List.finRange (m - 1)).filter (fun i => i.1 % 2 = p), ∀ Y, E i (E k Y) = E k (E i Y) := by
    intro p i hi k hk
    simp only [List.mem_filter, decide_eq_true_eq] at hi hk
    exact hpar i k (hi.2.trans hk.2.symm)
  have hA : ∀ p, IsHSProjection (A p) := fun p => by
    rw [hAdef]
    exact isHSProjection_listComp (fun i _ => hE i) (hc p)
  have hAfix : ∀ p Y, A p Y = Y ↔ ∀ i : Fin (m - 1), i.1 % 2 = p → E i Y = Y := fun p Y => by
    rw [hAdef, listComp_eq_self_iff (fun i _ => hE i) (hc p)]
    simp
  have hF := isHSProjection_intervalRowProj q n 0 n r
  have hEF : ∀ i Y, E i (intervalRowProj q n 0 n r Y) = intervalRowProj q n 0 n r Y := fun i Y => by
    rw [hEdef]
    exact intervalRowProj_comp (Nat.zero_le _) (hen (by omega)) r Y
  have hFfix : ∀ Y, intervalRowProj q n 0 n r Y = Y ↔ A 0 Y = Y ∧ A 1 Y = Y := fun Y => by
    rw [hAfix, hAfix]
    constructor
    · intro hY
      have h : ∀ i, E i Y = Y := fun i => by rw [← hY, hEF]
      exact ⟨fun i _ => h i, fun i _ => h i⟩
    · rintro ⟨h1, h2⟩
      refine intervalRowProj_fixed_of_blocks hst h0 hend hm hB hI r fun i hi => ?_
      have h : E ⟨i, by omega⟩ Y = Y := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact h1 ⟨i, by omega⟩ h
        · exact h2 ⟨i, by omega⟩ h
      rwa [hEdef] at h
  have hnorm := hsRe_even_odd_sub_le (N := m - 1) (by omega) hE (hA 0) (hA 1) hF (hAfix 0) (hAfix 1) hFfix hcomm
    (η := 1 / 4) (by norm_num) fun i k hik => by
      refine ⟨intervalRowProj q n (start i.1) (start (k.1 + 2)) r, isHSProjection_intervalRowProj _ _ _ _ r,
        fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · rw [hEdef]
        exact intervalRowProj_comp le_rfl (hle (by omega)) r Y
      · rw [hEdef]
        exact intervalRowProj_comp (hle (by omega)) le_rfl r Y
      · rw [hEdef, hEdef]
        have h1 := hB k.1 (by omega)
        have h2 := hI i.1 (by omega)
        have hk : i.1 + 2 = k.1 + 1 := by omega
        rw [hk] at h2 ⊢
        exact hsRe_intervalRowProj_sub_le (hle (by omega)) (hle (by omega)) (hle (by omega)) (hen (by omega)) h1 h2
          (hI k.1 (by omega)) r Y
  have hcos := two_mul_cos_path_nonneg (N := m - 1) (by omega) (η := 1 / 4) (by norm_num)
  have h := hsGap_of_layer_norm (e := fun i : Fin (m - 1) => i.1 % 2 = 0) hE (hA 0) (hA 1) hF
    (fun i k hi hk => hpar i k (hi.trans hk.symm)) (fun i k hi hk => hpar i k (by omega))
    (fun Y hY => (hAfix 0 Y).2 hY) (fun Y hY => (hAfix 1 Y).2 fun i hi => hY i (by omega))
    (fun Y hY => (hFfix Y).1 hY) hcos hnorm X
  rw [intervalRowProj_eq_zero r hX, sub_zero] at h
  simp only [hEdef] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hsRe_self_nonneg X)) h
  have h1 := Real.cos_le_one (Real.pi / (((m - 1 : ℕ) : ℝ) + 1))
  linarith only [h1]

/-- **The sum of the block forms on traceless operators.** -/
theorem half_mul_hsRe_le_sum_blockForm (hst : StrictMono start) (h0 : start 0 = 0) (hend : start m = n) (hm : 2 ≤ m)
    (hB : ∀ i < m, 32 ≤ q ^ (start (i + 1) - start i))
    (hI : ∀ i, i + 1 < m → 32 * j ≤ q ^ (start (i + 2) - start i)) {X : Op n q j} (hX : IsTracelessR X) :
    (j : ℝ) / 2 * hsRe X X ≤ ∑ i : Fin (m - 1), hsRe X (blockForm q j n (start i.1) (start (i.1 + 2)) X) := by
  have h1 : (j : ℝ) / 2 * hsRe X X ≤ ∑ r : Fin j, ∑ i : Fin (m - 1),
      hsRe X (X - rowProj (splitReg (chainInterval n (start i.1) (start (i.1 + 2))) q) r X) := by
    have h := Finset.sum_le_sum fun (r : Fin j) (_ : r ∈ Finset.univ) =>
      half_hsRe_le_sum_rowProj hst h0 hend hm hB hI r hX
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    ring
  rw [Finset.sum_comm] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  have hen : start (i.1 + 2) ≤ n := (hst.monotone (by omega : i.1 + 2 ≤ m)).trans_eq hend
  have hcard : Fintype.card (SiteReg (chainInterval n (start i.1) (start (i.1 + 2))) q) =
      q ^ (start (i.1 + 2) - start i.1) := by rw [card_SiteReg, card_chainInterval hen]
  have h := sum_hsRe_sub_rowProj_le (splitReg (chainInterval n (start i.1) (start (i.1 + 2))) q) (t := j)
    (by have := hI i.1 (by omega); omega) X
  rw [regionCopiesTwirl_splitReg, hcard, Nat.cast_pow] at h
  rwa [hsRe_blockForm]

end StrongKDesign

end
