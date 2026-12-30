import Designs.Weak.Relative.HigherMoments.Merging.WindowGap

/-!
# Three gates on three or four qubits

Let `P S` be the projections of the twirls over sets `S` of sites (`RegionProj`), and let `K(S) = ‖P S v‖²`. Let
`x, y, z, w` be different sites. This file bounds `‖P_{x,z} P_{x,y} P_g v‖²` for a third gate `g`, by the values `K(S)`
for the sets that the rule for two copies gives.

* `RegionProj.norm_sq_triple_le`: `g` has both sites in `{x, y, z}`, from the norm `1/2` for three sites.
* **`RegionProj.norm_sq_path_le`**: `g = {y, w}`, from the norms for three and four sites that hold for every number of
  copies.
* `RegionProj.norm_sq_brickwork_le`: `g = {z, w}`. This is brickwork on the path `y, x, z, w`, and its norm is an
  assumption.

For two copies the constants of the second bound are `17/25, 4/25, 4/25` instead of `0.636, 0.16, 0.204`.
-/

open Rqc

noncomputable section

namespace StrongKDesign

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]
  {P : Finset ι → V →ₗ[ℂ] V}

/-! ## Two bounds from `BlockSq` for small sets -/

/-- `BlockSq` for three different sites. The sets can be written in any order. -/
theorem BlockSq.three {c : ℝ} (hP : BlockSq P 1 1 1 c) {a b d : ι} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {S T U : Finset ι} (hS : {a} ∪ {b} = S) (hT : {b} ∪ {d} = T) (hU : {a} ∪ {b} ∪ {d} = U) :
    ProdSqLe (P S) (P T) (P U) c := by
  subst hS hT hU
  exact hP {a} {b} {d} (Finset.disjoint_singleton.2 hab) (Finset.disjoint_singleton.2 had)
    (Finset.disjoint_singleton.2 hbd) (Finset.card_singleton a) (Finset.card_singleton b) (Finset.card_singleton d)

/-- `BlockSq` for four different sites, two of them in the last block. The sets can be written in any order. -/
theorem BlockSq.four {c : ℝ} (hP : BlockSq P 1 1 2 c) {a b d d' : ι} (hab : a ≠ b) (had : a ≠ d) (had' : a ≠ d')
    (hbd : b ≠ d) (hbd' : b ≠ d') (hdd : d ≠ d') {S T U : Finset ι} (hS : {a} ∪ {b} = S) (hT : {b} ∪ {d, d'} = T)
    (hU : {a} ∪ {b} ∪ {d, d'} = U) : ProdSqLe (P S) (P T) (P U) c := by
  subst hS hT hU
  refine hP {a} {b} {d, d'} (Finset.disjoint_singleton.2 hab) (Finset.disjoint_singleton_left.2 ?_)
    (Finset.disjoint_singleton_left.2 ?_) (Finset.card_singleton a) (Finset.card_singleton b) (Finset.card_pair hdd)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨had, had'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbd, hbd'⟩

/-! ## The core of the path bound -/

/-- `‖m a + s b - c‖² ≥ 0`, expanded. -/
theorem norm_sq_comb_nonneg (m s : ℝ) (a b c : V) :
    0 ≤ m ^ 2 * ‖a‖ ^ 2 + 2 * m * (s * (inner ℂ a b).re - (inner ℂ a c).re) +
      (s ^ 2 * ‖b‖ ^ 2 - 2 * s * (inner ℂ b c).re + ‖c‖ ^ 2) := by
  have hn : ∀ (t : ℝ) (u : V), ‖(t : ℂ) • u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := fun t u => by
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hl : ∀ (t : ℝ) (u w : V), (inner ℂ ((t : ℂ) • u) w).re = t * (inner ℂ u w).re := fun t u w => by
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hr : (inner ℂ a ((s : ℂ) • b)).re = s * (inner ℂ a b).re := by
    rw [inner_smul_right, Complex.re_ofReal_mul]
  have h1 : ‖(m : ℂ) • a + ((s : ℂ) • b - c)‖ ^ 2 = ‖(m : ℂ) • a‖ ^ 2 +
      2 * (inner ℂ ((m : ℂ) • a) ((s : ℂ) • b - c)).re + ‖(s : ℂ) • b - c‖ ^ 2 := norm_add_sq (𝕜 := ℂ) _ _
  have h2 : ‖(s : ℂ) • b - c‖ ^ 2 = ‖(s : ℂ) • b‖ ^ 2 - 2 * (inner ℂ ((s : ℂ) • b) c).re + ‖c‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  rw [h2, hl, hl, hn, hn, inner_sub_right, Complex.sub_re, hr] at h1
  linarith only [h1, sq_nonneg ‖(m : ℂ) • a + ((s : ℂ) • b - c)‖]

/-- The real numbers in the proof of `path_core`. -/
theorem path_real {Y Z a S E N t c n pz pqz : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (ha : a ≤ 4 / 21 * Y)
    (hNa : N ≤ a) (hYN : Y * N ≤ a * (Y - a)) (hE : E ≤ 4 / 21 * Z) (hEp : E ≤ pz) (hn : n ≤ 1 / 4 * S)
    (hS : 0 ≤ S) (hpq : pqz ≤ 3 / 4 * E + 1 / 4 * S)
    (hsq : 0 ≤ 0.2795 ^ 2 * N + 2 * 0.2795 * (0.16 * t - c) + (0.16 ^ 2 * Z - 2 * 0.16 * S + n)) :
    a + 2 * c + pqz ≤ 0.16 * (a + 2 * t + pz) + 0.204 * (Y + Z) := by
  have key : 0.2795 * N ≤ 0.204 * Y - 0.84 * a := by
    rcases hY.eq_or_lt with h0 | h0
    · linarith only [hNa, ha, h0]
    · have k : 0 ≤ (4 / 21 * Y - a) * (1.1195 * Y - 0.2795 * (a + 4 / 21 * Y)) :=
        mul_nonneg (sub_nonneg.2 ha) (by linarith only [ha, hY])
      refine le_of_mul_le_mul_left ?_ h0
      linarith only [hYN, k, sq_nonneg Y]
  linarith only [hsq, key, hE, hEp, hn, hS, hpq, hZ]

/-- **The core of `RegionProj.norm_sq_path_le`**, for a vector `X` in the range of `r` with `G X = 0`. In the
application `p, q, r` are the projections of the gates `{x, z}`, `{x, y}`, `{y, w}`, and `e, f, G` those of
`{x, y, z}`, `{x, y, w}`, `{x, y, z, w}`. The vector is split into `f X` and `X - f X`. -/
theorem path_core {p q r e f G : V →ₗ[ℂ] V} (hp : p.IsSymmetricProjection) (hq : q.IsSymmetricProjection)
    (hr : r.IsSymmetricProjection) (he : e.IsSymmetricProjection) (hf : f.IsSymmetricProjection)
    (hpr : ∀ x, p (r x) = r (p x)) (hep : ∀ x, e (p x) = e x) (hqf : ∀ x, q (f x) = f x) (hrf : ∀ x, r (f x) = f x)
    (hfq : ∀ x, f (q x) = f x) (hfr : ∀ x, f (r x) = f x) (hGf : ∀ x, G (f x) = G x)
    (F1 : ∀ u, ‖p (q u)‖ ^ 2 ≤ 3 / 4 * ‖e u‖ ^ 2 + 1 / 4 * ‖q u‖ ^ 2)
    (F2 : ∀ u, ‖r (q u)‖ ^ 2 ≤ 3 / 4 * ‖f u‖ ^ 2 + 1 / 4 * ‖q u‖ ^ 2)
    (F3 : ∀ u, f u = u → G u = 0 → ‖p u‖ ^ 2 ≤ 4 / 21 * ‖u‖ ^ 2)
    (F4 : ∀ u, r u = u → G u = 0 → ‖e u‖ ^ 2 ≤ 4 / 21 * ‖u‖ ^ 2) {X : V} (hX : r X = X) (hGX : G X = 0) :
    ‖p (q X)‖ ^ 2 ≤ 0.16 * ‖p X‖ ^ 2 + 0.204 * ‖X‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = f X := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = X - y := ⟨_, rfl⟩
  have fy : f y = y := by rw [hy, symProj_idem hf]
  have qy : q y = y := by rw [hy, hqf]
  have ry : r y = y := by rw [hy, hrf]
  have Gy : G y = 0 := by rw [hy, hGf, hGX]
  have rz : r z = z := by rw [hz, map_sub, hX, ry]
  have fz : f z = 0 := by rw [hz, map_sub, fy, ← hy, sub_self]
  have Gz : G z = 0 := by rw [hz, map_sub, hGX, Gy, sub_zero]
  obtain ⟨v, hv⟩ : ∃ v, v = p y := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = v - f v := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = r (q z) := ⟨_, rfl⟩
  have pv : p v = v := by rw [hv, symProj_idem hp]
  have rv : r v = v := by rw [hv, ← hpr, ry]
  have fu : f u = 0 := by rw [hu, hfr, hfq, fz]
  -- the inner products
  have iv : ∀ w, f w = 0 → inner ℂ v1 w = inner ℂ v w := fun w hw => by
    rw [hv1, inner_sub_left, hf.isSymmetric, hw, inner_zero_right, sub_zero]
  have it : inner ℂ v (p z) = inner ℂ v1 z := by rw [iv z fz, ← hp.isSymmetric, pv]
  have ic : inner ℂ v (p (q z)) = inner ℂ v1 u := by
    rw [iv u fu, ← hp.isSymmetric, pv, hu, ← hr.isSymmetric, rv]
  have iS : (inner ℂ z u).re = ‖q z‖ ^ 2 := by rw [hu, ← hr.isSymmetric, rz, symProj_re_inner hq]
  -- the part of `v = p f X` outside the range of `f`
  have ha : ‖v‖ ^ 2 ≤ ‖y‖ * ‖f v‖ := by
    have e1 : inner ℂ y (f v) = inner ℂ y (p y) := by rw [← hf.isSymmetric, fy, hv]
    have e2 := symProj_re_inner hp y
    rw [← e1, ← hv] at e2
    rw [← e2]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have hN := symProj_norm_sq_sub hf v
  rw [← hv1] at hN
  have hYN : ‖y‖ ^ 2 * ‖v1‖ ^ 2 ≤ ‖v‖ ^ 2 * (‖y‖ ^ 2 - ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (sq_nonneg _) ha 2
    rw [mul_pow] at h
    rw [hN]
    linarith only [h]
  -- the norms in the statement
  have hXs : ‖X‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    have h := symProj_norm_sq_sub hf X
    rw [← hy, ← hz] at h
    linarith only [h]
  have hpX : ‖p X‖ ^ 2 = ‖v‖ ^ 2 + 2 * (inner ℂ v1 z).re + ‖p z‖ ^ 2 := by
    have h : p X = v + p z := by rw [hz, map_sub, hv, add_sub_cancel]
    rw [h, ← it]
    exact norm_add_sq (𝕜 := ℂ) _ _
  have hpqX : ‖p (q X)‖ ^ 2 = ‖v‖ ^ 2 + 2 * (inner ℂ v1 u).re + ‖p (q z)‖ ^ 2 := by
    have h : p (q X) = v + p (q z) := by rw [hz, map_sub, qy, map_sub, hv, add_sub_cancel]
    rw [h, ← ic]
    exact norm_add_sq (𝕜 := ℂ) _ _
  have hEp : ‖e z‖ ^ 2 ≤ ‖p z‖ ^ 2 := by
    have h := symProj_norm_sq_sub he (p z)
    rw [hep] at h
    linarith only [h, sq_nonneg ‖p z - e z‖]
  have hn : ‖u‖ ^ 2 ≤ 1 / 4 * ‖q z‖ ^ 2 := by
    have h := F2 z
    rw [fz, ← hu, norm_zero] at h
    linarith only [h]
  have hva : ‖v‖ ^ 2 ≤ 4 / 21 * ‖y‖ ^ 2 := by
    rw [hv]
    exact F3 y fy Gy
  have hsq := norm_sq_comb_nonneg 0.2795 0.16 v1 z u
  rw [iS] at hsq
  rw [hXs, hpX, hpqX]
  exact path_real (sq_nonneg _) (sq_nonneg _) hva (by linarith only [hN, sq_nonneg ‖f v‖]) hYN
    (F4 z rz Gz) hEp hn (sq_nonneg _) (F1 z) hsq

/-! ## The three bounds -/

/-- The third gate has both sites in `{x, y, z}`, and is not `{x, y}`. -/
theorem RegionProj.norm_sq_triple_le (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2)) {x y z : ι} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {g : Finset ι} (hg : g = {x, z} ∨ g = {y, z}) (v : V) :
    ‖P {x, z} (P {x, y} (P g v))‖ ^ 2 ≤ 15 / 16 * ‖P {x, y, z} v‖ ^ 2 + 1 / 16 * ‖P g v‖ ^ 2 := by
  have k1 : ProdSqLe (P {x, z}) (P {x, y}) (P {x, y, z}) ((1 / 2) ^ 2) := by
    refine h1.three (a := z) (b := x) (d := y) hxz.symm hyz.symm hxy ?_ ?_ ?_ <;> grind
  have k2 : ProdSqLe (P {x, y}) (P g) (P {x, y, z}) ((1 / 2) ^ 2) := by
    rcases hg with rfl | rfl
    · refine h1.three (a := y) (b := x) (d := z) hxy.symm hyz hxz ?_ ?_ ?_ <;> grind
    · refine h1.three (a := x) (b := y) (d := z) hxy hxz hyz ?_ ?_ ?_ <;> grind
  have sp : ({x, z} : Finset ι) ⊆ {x, y, z} := by simp [Finset.insert_subset_iff]
  have sq : ({x, y} : Finset ι) ⊆ {x, y, z} := by simp [Finset.insert_subset_iff]
  have sg : g ⊆ {x, y, z} := by rcases hg with rfl | rfl <;> simp [Finset.insert_subset_iff]
  obtain ⟨u, hu⟩ : ∃ u, u = P g v - P {x, y, z} v := ⟨_, rfl⟩
  have gu : P g u = u := by rw [hu, map_sub, symProj_idem (h.proj g), h.fix sg]
  have eu : P {x, y, z} u = 0 := by rw [hu, map_sub, h.absorb sg, symProj_idem (h.proj _), sub_self]
  have hW : P {x, z} (P {x, y} u) = P {x, z} (P {x, y} (P g v)) - P {x, y, z} v := by
    rw [hu, map_sub, map_sub, h.fix sq, h.fix sp]
  have h2 := k2 u
  have h3 := k1 (P {x, y} u)
  rw [gu, eu, sub_zero] at h2
  rw [symProj_idem (h.proj _), h.absorb sq, eu, sub_zero, hW] at h3
  have p1 := symProj_norm_sq_sub (h.proj {x, y, z}) (P {x, z} (P {x, y} (P g v)))
  rw [h.absorb sp, h.absorb sq, h.absorb sg] at p1
  have p2 := symProj_norm_sq_sub (h.proj {x, y, z}) (P g v)
  rw [h.absorb sg, ← hu] at p2
  linarith only [h2, h3, p1, p2]

/-- **The third gate connects `y` with a fourth site.** The path is `z, x, y, w`. -/
theorem RegionProj.norm_sq_path_le (h : RegionProj P) (h1 : BlockSq P 1 1 1 ((1 / 2) ^ 2))
    (h2 : BlockSq P 1 1 2 (4 / 21)) {x y z w : ι} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w) (hyw : y ≠ w)
    (hzw : z ≠ w) (v : V) :
    ‖P {x, z} (P {x, y} (P {y, w} v))‖ ^ 2 ≤
      0.636 * ‖P {x, y, z, w} v‖ ^ 2 + 0.16 * ‖P {x, z} v‖ ^ 2 + 0.204 * ‖P {z} v‖ ^ 2 := by
  have k1 : ProdSqLe (P {x, z}) (P {x, y}) (P {x, y, z}) ((1 / 2) ^ 2) := by
    refine h1.three (a := z) (b := x) (d := y) hxz.symm hyz.symm hxy ?_ ?_ ?_ <;> grind
  have k2 : ProdSqLe (P {y, w}) (P {x, y}) (P {x, y, w}) ((1 / 2) ^ 2) := by
    refine h1.three (a := w) (b := y) (d := x) hyw.symm hxw.symm hxy.symm ?_ ?_ ?_ <;> grind
  have k3 : ProdSqLe (P {x, z}) (P {x, y, w}) (P {x, y, z, w}) (4 / 21) := by
    refine h2.four (a := z) (b := x) (d := y) (d' := w) hxz.symm hyz.symm hzw hxy hxw hyw ?_ ?_ ?_ <;> grind
  have k4 : ProdSqLe (P {y, w}) (P {x, y, z}) (P {x, y, z, w}) (4 / 21) := by
    refine h2.four (a := w) (b := y) (d := x) (d' := z) hyw.symm hxw.symm hzw.symm hxy.symm hyz hxz ?_ ?_ ?_ <;> grind
  have k4' := k4.symm (by norm_num) (h.proj _) (h.proj _) (h.proj _)
  have pe : ({x, z} : Finset ι) ⊆ {x, y, z} := by simp [Finset.insert_subset_iff]
  have qe : ({x, y} : Finset ι) ⊆ {x, y, z} := by simp [Finset.insert_subset_iff]
  have qf : ({x, y} : Finset ι) ⊆ {x, y, w} := by simp [Finset.insert_subset_iff]
  have rf : ({y, w} : Finset ι) ⊆ {x, y, w} := by simp
  have fG : ({x, y, w} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have pG : ({x, z} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have qG : ({x, y} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have rG : ({y, w} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have sG : ({z} : Finset ι) ⊆ {x, y, z, w} := by simp
  have sp : ({z} : Finset ι) ⊆ {x, z} := by simp
  have dpr : Disjoint ({x, z} : Finset ι) {y, w} := by simp [hxy.symm, hyz, hxw.symm, hzw.symm]
  have dsq : Disjoint ({z} : Finset ι) {x, y} := by simp [hxz.symm, hyz.symm]
  have dsr : Disjoint ({z} : Finset ι) {y, w} := by simp [hyz.symm, hzw]
  -- the vector `X = r s v - G v`
  obtain ⟨X, hX⟩ : ∃ X, X = P {y, w} (P {z} v) - P {x, y, z, w} v := ⟨_, rfl⟩
  have rX : P {y, w} X = X := by rw [hX, map_sub, symProj_idem (h.proj _), h.fix rG]
  have GX : P {x, y, z, w} X = 0 := by
    rw [hX, map_sub, h.absorb rG, h.absorb sG, symProj_idem (h.proj _), sub_self]
  have pqX : P {x, z} (P {x, y} X) = P {x, z} (P {x, y} (P {y, w} v)) - P {x, y, z, w} v := by
    rw [hX, map_sub, map_sub, h.fix qG, h.fix pG, ← h.comm dsr, ← h.comm dsq, h.absorb sp]
  have pX : P {x, z} X = P {y, w} (P {x, z} v) - P {x, y, z, w} v := by
    rw [hX, map_sub, h.fix pG, h.comm dpr, h.absorb sp]
  have n1 := symProj_norm_sq_sub (h.proj {x, y, z, w}) (P {x, z} (P {x, y} (P {y, w} v)))
  rw [h.absorb pG, h.absorb qG, h.absorb rG, ← pqX] at n1
  have n2 := symProj_norm_sq_sub (h.proj {x, y, z, w}) (P {y, w} (P {z} v))
  rw [h.absorb rG, h.absorb sG, ← hX] at n2
  have n3 := symProj_norm_sq_sub (h.proj {x, y, z, w}) (P {y, w} (P {x, z} v))
  rw [h.absorb rG, h.absorb pG, ← pX] at n3
  have n4 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le {y, w} (P {z} v)) 2
  have n5 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le {y, w} (P {x, z} v)) 2
  have core : ‖P {x, z} (P {x, y} X)‖ ^ 2 ≤ 0.16 * ‖P {x, z} X‖ ^ 2 + 0.204 * ‖X‖ ^ 2 := by
    refine path_core (e := P {x, y, z}) (f := P {x, y, w}) (G := P {x, y, z, w}) (h.proj _) (h.proj _) (h.proj {y, w})
      (h.proj _) (h.proj _) (h.comm dpr) (h.absorb pe) (h.fix qf) (h.fix rf) (h.absorb qf) (h.absorb rf) (h.absorb fG)
      (fun u => ?_) (fun u => ?_) (fun u hu hG => ?_) (fun u hu hG => ?_) rX GX
    · have h3 := k1.norm_sq_le (h.proj _) (h.proj _) (h.fix pe) (h.fix qe) (symProj_idem (h.proj _) u)
      rw [h.absorb qe] at h3
      linarith only [h3]
    · have h3 := k2.norm_sq_le (h.proj _) (h.proj _) (h.fix rf) (h.fix qf) (symProj_idem (h.proj _) u)
      rw [h.absorb qf] at h3
      linarith only [h3]
    · have h3 := k3 u
      rwa [hu, hG, sub_zero] at h3
    · have h3 := k4' u
      rwa [hu, hG, sub_zero] at h3
  linarith only [core, n1, n2, n3, n4, n5]

/-- **The third gate connects `z` with a fourth site.** The path is `y, x, z, w`, and the gates are one period of
brickwork. -/
theorem RegionProj.norm_sq_brickwork_le (h : RegionProj P) {x y z w : ι} (_hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxw : x ≠ w) (hyw : y ≠ w) (_hzw : z ≠ w)
    (hb : ∀ v, ‖P {x, z} (P {x, y} (P {z, w} v)) - P {x, y, z, w} v‖ ^ 2 ≤ 8 / 25 * ‖v‖ ^ 2) (v : V) :
    ‖P {x, z} (P {x, y} (P {z, w} v))‖ ^ 2 ≤
      0.68 * ‖P {x, y, z, w} v‖ ^ 2 + 0.16 * ‖P {x, y} v‖ ^ 2 + 0.16 * ‖P {z, w} v‖ ^ 2 := by
  have pG : ({x, z} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have qG : ({x, y} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have rG : ({z, w} : Finset ι) ⊆ {x, y, z, w} := by simp [Finset.insert_subset_iff]
  have dqr : Disjoint ({x, y} : Finset ι) {z, w} := by simp [hxz.symm, hyz.symm, hxw.symm, hyw.symm]
  obtain ⟨u, hu⟩ : ∃ u, u = P {x, y} (P {z, w} v) - P {x, y, z, w} v := ⟨_, rfl⟩
  have qu : P {x, y} u = u := by rw [hu, map_sub, symProj_idem (h.proj _), h.fix qG]
  have ru : P {z, w} u = u := by rw [hu, map_sub, ← h.comm dqr, symProj_idem (h.proj _), h.fix rG]
  have Gu : P {x, y, z, w} u = 0 := by
    rw [hu, map_sub, h.absorb qG, h.absorb rG, symProj_idem (h.proj _), sub_self]
  have pu : P {x, z} u = P {x, z} (P {x, y} (P {z, w} v)) - P {x, y, z, w} v := by rw [hu, map_sub, h.fix pG]
  have h1 := hb u
  rw [ru, qu, Gu, sub_zero, pu] at h1
  have n1 := symProj_norm_sq_sub (h.proj {x, y, z, w}) (P {x, z} (P {x, y} (P {z, w} v)))
  rw [h.absorb pG, h.absorb qG, h.absorb rG] at n1
  have n2 := symProj_norm_sq_sub (h.proj {x, y, z, w}) (P {x, y} (P {z, w} v))
  rw [h.absorb qG, h.absorb rG, ← hu] at n2
  have n3 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le {x, y} (P {z, w} v)) 2
  have n4 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le {z, w} (P {x, y} v)) 2
  rw [← h.comm dqr] at n4
  linarith only [h1, n1, n2, n3, n4]

end StrongKDesign

end
