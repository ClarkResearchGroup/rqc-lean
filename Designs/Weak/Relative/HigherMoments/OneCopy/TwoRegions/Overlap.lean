import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.RegionStep
import RqcLean.Matrix.Projections.AlmostCommuting

/-!
# Low degree on two overlapping regions gives low degree on the union

Part D of the plan, Lemma 5. Let `R` and `S` have a common site. If the Casimir operators of `R` and of `S` are at
most `τ` and `v`, then that of `R ∪ S` is at most of order `(1 + τ) (1 + v)^C₃`, up to a part whose norm decays with a
power of the excess.

* `exists_portions_le`: sites of `S` are added to `R` in portions; the errors of the steps add up.
* `norm_sq_regionVLow_last_le`: the end of the chain, where the common part is large.
* **`exists_norm_overlap_le`**: the overlap lemma.

**Proof idea.** Let `Y = 1 + w'` for the value `w'` on `R ∪ S`. Add the sites of `S \ R` to `R` in a bounded number of
portions of dimension about `Y^c`. In each step a small rotation of the new portion and a common site of `R` and `S`
almost fixes the operator, because its degree on `S` is small, but raises the Casimir operator of the region almost to
the value on the larger region (`exists_norm_regionVLow_step_le`). So the value on the larger region cannot be much
larger. After a bounded number of steps the region is `R ∪ S`, or the common part is so large that the operators of the
region and of `S` almost commute, and that of `R ∪ S` is almost bounded by their sum (`regionV_union_le`,
`norm_commutator_regionV_le`).

**Numbers.** With `m₀` from the step, `J = 320 m₀` portions and `N = 68 J` put `y = Y^(1/N)` and `g^N = Y / ((1 + τ)
(1 + v)^N)`. The portions have dimension about `y^1360 = Y^(20/J)`, the angle is `1 / (g (1 + v))`, and the thresholds
start at `max (1 + τ) y^(17 J)` and grow by the factor `g^17 (1 + v)^16`. All powers are natural.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Larger thresholds give longer projections. -/
theorem norm_regionVLow_apply_mono (R : Finset (Fin n)) {τ τ' : ℝ} (h : τ ≤ τ') (x : OpSpace n q t α) :
    ‖regionVLow q t α R τ x‖ ≤ ‖regionVLow q t α R τ' x‖ := by
  have h1 : regionVLow q t α R τ x = regionVLow q t α R τ (regionVLow q t α R τ' x) :=
    (DFunLike.congr_fun (regionVLow_mul_regionVLow R h) x).symm
  rw [h1]
  exact Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow R τ) _

/-! ## The chain of regions -/

/-- **Portions of sites.** Let `T j` be increasing thresholds. If every step from a region to a larger one with at most
`a` new sites of `S` costs at most `ε`, then `j` steps cost at most `j ε`. The new sites are all of `S \ R`, or exactly
`j a` of them. -/
theorem exists_portions_le {R S : Finset (Fin n)} {k : Fin n} (hkR : k ∈ R) (hkS : k ∈ S) {a : ℕ} (ha : 1 ≤ a)
    {T : ℕ → ℝ} (hT : ∀ j, T j ≤ T (j + 1)) {ε : ℝ} (hε : 0 ≤ ε) {x : OpSpace n q t α}
    (hstep : ∀ (Q K B : Finset (Fin n)) (j : ℕ), Disjoint Q (K ∪ B) → Disjoint K B → K.Nonempty → B.Nonempty →
      K ∪ B ⊆ S → (K ∪ B).card ≤ a + 1 →
        ‖regionVLow q t α (Q ∪ K) (T j) ((1 - regionVLow q t α (Q ∪ (K ∪ B)) (T (j + 1))) x)‖ ≤ ε * ‖x‖) (j : ℕ) :
    ∃ B : Finset (Fin n), B ⊆ S \ R ∧ B.card = min (j * a) (S \ R).card ∧
      ‖regionVLow q t α R (T 0) x‖ ≤ j * ε * ‖x‖ + ‖regionVLow q t α (R ∪ B) (T j) x‖ := by
  induction j with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [Finset.union_empty, Nat.cast_zero, zero_mul, zero_mul, zero_add]
  | succ j ih =>
    obtain ⟨B, hB, hBc, hBx⟩ := ih
    have hεx : 0 ≤ ε * ‖x‖ := mul_nonneg hε (norm_nonneg _)
    have hcast : ((j + 1 : ℕ) : ℝ) * ε * ‖x‖ = j * ε * ‖x‖ + ε * ‖x‖ := by
      push_cast
      ring
    rw [hcast]
    have hmul : (j + 1) * a = j * a + a := Nat.succ_mul j a
    rcases le_or_gt (S \ R).card (j * a) with hle | hlt
    · -- all sites have been added
      refine ⟨B, hB, ?_, ?_⟩
      · rw [hBc, min_eq_right hle, min_eq_right (hle.trans (by omega))]
      · have h1 := norm_regionVLow_apply_mono (R ∪ B) (hT j) x
        linarith only [hBx, h1, hεx]
    · rw [min_eq_left hlt.le] at hBc
      obtain ⟨B', hBB', hB', hB'c⟩ := Finset.exists_subsuperset_card_eq hB
        (n := min ((j + 1) * a) (S \ R).card) (by omega) (min_le_right _ _)
      refine ⟨B', hB', hB'c, ?_⟩
      -- the new portion
      have hdc : (B' \ B).card = B'.card - B.card := Finset.card_sdiff_of_subset hBB'
      have hDne : (B' \ B).Nonempty := by
        rw [← Finset.card_pos]
        omega
      have hDS : ∀ i ∈ B' \ B, i ∈ S ∧ i ∉ R ∧ i ∉ B := fun i hi => by
        have h1 := Finset.mem_sdiff.1 (hB' (Finset.mem_sdiff.1 hi).1)
        exact ⟨h1.1, h1.2, (Finset.mem_sdiff.1 hi).2⟩
      have hkRB : k ∈ R ∪ B := Finset.mem_union_left _ hkR
      have hKB : Disjoint ({k} : Finset (Fin n)) (B' \ B) := by
        rw [Finset.disjoint_singleton_left]
        exact fun h => (hDS k h).2.1 hkR
      have hQ : Disjoint ((R ∪ B).erase k) ({k} ∪ B' \ B) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
        rcases Finset.mem_union.1 hi' with h3 | h3
        · exact h1 (Finset.mem_singleton.1 h3)
        · rcases Finset.mem_union.1 h2 with h4 | h4
          · exact (hDS i h3).2.1 h4
          · exact (hDS i h3).2.2 h4
      have hU : (R ∪ B).erase k ∪ {k} = R ∪ B := by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hkRB]
      have hU' : (R ∪ B).erase k ∪ ({k} ∪ B' \ B) = R ∪ B' := by
        rw [← Finset.union_assoc, hU, Finset.union_assoc, Finset.union_sdiff_of_subset hBB']
      have hcard : (({k} : Finset (Fin n)) ∪ B' \ B).card ≤ a + 1 := by
        have h1 := Finset.card_union_le ({k} : Finset (Fin n)) (B' \ B)
        rw [Finset.card_singleton] at h1
        omega
      have h1 := hstep ((R ∪ B).erase k) {k} (B' \ B) j hQ hKB (Finset.singleton_nonempty k) hDne
        (Finset.union_subset (Finset.singleton_subset_iff.2 hkS) fun i hi => (hDS i hi).1) hcard
      rw [hU, hU'] at h1
      -- insert the projection for the larger region
      have h2 : regionVLow q t α (R ∪ B) (T j) x =
          regionVLow q t α (R ∪ B) (T j) ((1 - regionVLow q t α (R ∪ B') (T (j + 1))) x) +
            regionVLow q t α (R ∪ B) (T j) (regionVLow q t α (R ∪ B') (T (j + 1)) x) := by
        rw [← map_add]
        congr 1
        change x = x - regionVLow q t α (R ∪ B') (T (j + 1)) x + regionVLow q t α (R ∪ B') (T (j + 1)) x
        rw [sub_add_cancel]
      have h3 : ‖regionVLow q t α (R ∪ B) (T j) x‖ ≤ ε * ‖x‖ + ‖regionVLow q t α (R ∪ B') (T (j + 1)) x‖ := by
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add h1
          (Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow _ _) _))
      linarith only [hBx, h3]

/-! ## The end of the chain -/

/-- **A large common part.** Let `x` be an eigenvector of `regionV (R ∪ S)` with eigenvalue `lam`, and `regionV S ≤ v`
on `x`. If the common part of `R` and `S` has dimension at least `(1 + lam)⁴`, then the part of `x` with
`regionV R ≤ T` is small as soon as `lam` is much larger than `T` and `v`. -/
theorem norm_sq_regionVLow_last_le (hq : 1 ≤ q) {R S : Finset (Fin n)} {T v lam : ℝ} (hT : 1 ≤ T) (hv : 0 ≤ v)
    (hlam : 0 ≤ lam) (hcard : (1 + lam) ^ 4 ≤ (q : ℝ) ^ (R ∩ S).card) {x : OpSpace n q t α}
    (hx : regionV q t α (R ∪ S) x = (lam : ℂ) • x) (hxS : regionVLow q t α S v x = x) :
    lam * ‖regionVLow q t α R T x‖ ^ 2 ≤ 4 * (T / 4 + v + 48) * ‖x‖ ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, d = ⌊lam⌋₊ := ⟨_, rfl⟩
  have hdlam : (d : ℝ) ≤ lam := by
    rw [hd]
    exact Nat.floor_le hlam
  have hlt : lam < d + 1 := by
    rw [hd]
    exact Nat.lt_floor_add_one lam
  -- vectors in the eigenspace have degree at most `d`
  have hlow : ∀ z : OpSpace n q t α, regionV q t α (R ∪ S) z = (lam : ℂ) • z →
      hsCLM (regionLow d t (R ∪ S) α) z = z := fun z hz => by
    obtain ⟨Z, rfl⟩ := (Rqc.vecE (ι := PReg n q t 0 × α)).surjective z
    rw [Rqc.hsCLM_vecE, regionLow_eq_self_of_eigenvector hq hz hlt]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨M, hM⟩ : ∃ M, M = (q : ℝ) ^ (R ∩ S).card := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact pow_pos hqpos _
  rw [← hM] at hcard
  have hd4 : (d : ℝ) ^ 4 ≤ M :=
    (pow_le_pow_left₀ (Nat.cast_nonneg d) (hdlam.trans (by linarith only [])) 4).trans hcard
  have hd2 : (d : ℝ) ^ 2 ≤ M := by
    refine le_trans ?_ hcard
    calc (d : ℝ) ^ 2 ≤ (1 + lam) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) (hdlam.trans (by linarith only [])) 2
      _ ≤ (1 + lam) ^ 4 := pow_le_pow_right₀ (by linarith only [hlam]) (by norm_num)
  have h1 := Rqc.norm_sq_specLow_apply_le_of_almost_commute (A := regionV q t α R) (B := regionV q t α S)
    (W := regionV q t α (R ∪ S)) (T := T) (v := v) (ε := 8 * (d : ℝ) ^ 2 / M) (ε' := 40 * (d : ℝ) ^ 4 / M)
    (regionV_nonneg R) (commute_regionV (Or.inr (Or.inl Finset.subset_union_left))) hT hv (by positivity)
    (by positivity)
    (fun z hz => by
      rw [hM]
      exact regionV_union_le hq R S (hlow z hz))
    (fun z hz => by
      rw [hM]
      exact norm_commutator_regionV_le hq R S (hlow z hz)) hx
    (Rqc.norm_apply_le_of_specLow_eq (regionV_nonneg S) hv hxS) hlam
  have h2 : 8 * (d : ℝ) ^ 2 / M ≤ 8 := by
    rw [div_le_iff₀ hM0]
    linarith only [hd2]
  have h3 : 40 * (d : ℝ) ^ 4 / M ≤ 40 := by
    rw [div_le_iff₀ hM0]
    linarith only [hd4]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [h2, h3]

/-! ## The numbers -/

/-- The thresholds `T₀ G^j` with `T₀ = max T y^(17 J)` and `G = g^17 V^16` stay below `y^(68 J) / g`. -/
theorem mul_threshold_le {T V g y : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hT : 1 ≤ T) (hV : 1 ≤ V) (hg : 1 ≤ g) (hgy : g ≤ y)
    (hVy : V ≤ y) (h : T * V ^ (68 * J) * g ^ (68 * J) = y ^ (68 * J)) :
    g * (max T (y ^ (17 * J)) * (g ^ 17 * V ^ 16) ^ J) ≤ y ^ (68 * J) := by
  have hg0 : 0 ≤ g := by linarith only [hg]
  have hV0 : 0 ≤ V := by linarith only [hV]
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hy1 : 1 ≤ y := hg.trans hgy
  have hy0 : 0 ≤ y := by linarith only [hy1]
  have hG : (g ^ 17 * V ^ 16) ^ J = g ^ (17 * J) * V ^ (16 * J) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hG]
  rcases le_total (y ^ (17 * J)) T with h1 | h1
  · rw [max_eq_left h1]
    calc g * (T * (g ^ (17 * J) * V ^ (16 * J))) = T * V ^ (16 * J) * g ^ (17 * J + 1) := by ring
      _ ≤ T * V ^ (68 * J) * g ^ (68 * J) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (by omega)) hT0)
          (pow_le_pow_right₀ hg (by omega)) (pow_nonneg hg0 _) (by positivity)
      _ = _ := h
  · rw [max_eq_right h1]
    calc g * (y ^ (17 * J) * (g ^ (17 * J) * V ^ (16 * J)))
        ≤ y * (y ^ (17 * J) * (y ^ (17 * J) * y ^ (16 * J))) := by gcongr
      _ = y ^ (1 + 17 * J + 17 * J + 16 * J) := by ring
      _ ≤ y ^ (68 * J) := pow_le_pow_right₀ hy1 (by omega)

/-- The error of one step: with the angle `1 / (g V)` and `τ' + 1 = g^17 V^16 T` it is a power of `1 / g`. -/
theorem step_error_le {C T V g d s : ℝ} (hC : 1 ≤ C) (hT : 1 ≤ T) (hV : 1 ≤ V) (hg : 2 ≤ g) (hdV : d ≤ V)
    (hs : 0 ≤ s) : 8 * d * (g * V)⁻¹ + √(T ^ s * (C * (g * V)⁻¹⁻¹ ^ 16 / (T * (g ^ 17 * V ^ 16) - 1)) ^ s) ≤
      8 / g + √((2 * C / g) ^ s) := by
  have hg0 : 0 < g := by linarith only [hg]
  have hV0 : 0 < V := by linarith only [hV]
  have hT0 : 0 < T := by linarith only [hT]
  have h1 : 8 * d * (g * V)⁻¹ ≤ 8 / g := by
    rw [mul_inv, div_eq_mul_inv]
    have h2 : d * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hV0]
      exact hdV
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hg0.le)
    linarith only [h3]
  -- the new threshold is at least half of `T g^17 V^16`
  have h2 : 2 ≤ T * (g ^ 17 * V ^ 16) := by
    have h3 : 2 ≤ g ^ 17 := hg.trans (le_self_pow₀ (by linarith only [hg]) (by norm_num))
    have h4 : 1 ≤ V ^ 16 := one_le_pow₀ hV
    calc (2 : ℝ) = 1 * (2 * 1) := by norm_num
      _ ≤ _ := mul_le_mul hT (mul_le_mul h3 h4 zero_le_one (by positivity)) (by norm_num) hT0.le
  have h3 : 0 < T * (g ^ 17 * V ^ 16) - 1 := by linarith only [h2]
  have h4 : T * (C * (g * V)⁻¹⁻¹ ^ 16 / (T * (g ^ 17 * V ^ 16) - 1)) ≤ 2 * C / g := by
    rw [inv_inv, ← mul_div_assoc, div_le_div_iff₀ h3 hg0]
    have h5 : T * (C * (g * V) ^ 16) * g = C * (T * (g ^ 17 * V ^ 16)) := by ring
    rw [h5]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (by linarith only [hC] : (0 : ℝ) ≤ C)]
  have h5 : 0 ≤ C * (g * V)⁻¹⁻¹ ^ 16 / (T * (g ^ 17 * V ^ 16) - 1) :=
    div_nonneg (mul_nonneg (by linarith only [hC]) (by positivity)) h3.le
  refine add_le_add h1 (Real.sqrt_le_sqrt ?_)
  rw [← Real.mul_rpow hT0.le h5]
  exact Real.rpow_le_rpow (mul_nonneg hT0.le h5) h4 hs

/-- The sum of all errors. -/
theorem total_error_le {C g s : ℝ} {J : ℕ} (hC : 1 ≤ C) (hg : 1 ≤ g) (hs : 0 ≤ s) (hs1 : s ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a ≤ J * (8 / g + √((2 * C / g) ^ s)) + b) (hb1 : b ^ 2 ≤ 400 / g) :
    a ^ 2 ≤ (192 * (J : ℝ) ^ 2 + 6 * C * (J : ℝ) ^ 2 + 1200) * g⁻¹ ^ s := by
  have hg0 : 0 < g := by linarith only [hg]
  have hi0 : 0 < g⁻¹ := inv_pos.2 hg0
  have hi1 : g⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg
  obtain ⟨u, hu⟩ : ∃ u, u = g⁻¹ ^ s := ⟨_, rfl⟩
  have hu1 : g⁻¹ ≤ u := by
    rw [hu]
    calc g⁻¹ = g⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hi0 hi1 hs1
  have hu0 : 0 ≤ u := hi0.le.trans hu1
  obtain ⟨p, hp⟩ : ∃ p, p = 8 / g := ⟨_, rfl⟩
  have hp2 : p ^ 2 ≤ 64 * u := by
    have h1 : p ^ 2 = 64 * (g⁻¹ * g⁻¹) := by
      rw [hp]
      ring
    have h2 : g⁻¹ * g⁻¹ ≤ g⁻¹ * 1 := mul_le_mul_of_nonneg_left hi1 hi0.le
    rw [h1]
    linarith only [h2, hu1]
  obtain ⟨r, hr⟩ : ∃ r, r = √((2 * C / g) ^ s) := ⟨_, rfl⟩
  have hr2 : r ^ 2 ≤ 2 * C * u := by
    have h2C : 1 ≤ 2 * C := by linarith only [hC]
    have h1 : (2 * C) ^ s ≤ 2 * C := by
      calc (2 * C) ^ s ≤ (2 * C) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2C hs1
        _ = 2 * C := Real.rpow_one _
    rw [hr, Real.sq_sqrt (Real.rpow_nonneg (div_nonneg (by linarith only [h2C]) hg0.le) _), div_eq_mul_inv,
      Real.mul_rpow (by linarith only [h2C]) hi0.le, ← hu]
    exact mul_le_mul_of_nonneg_right h1 hu0
  have hb2 : b ^ 2 ≤ 400 * u := by
    refine hb1.trans ?_
    rw [div_eq_mul_inv]
    linarith only [hu1]
  rw [← hp, ← hr] at h
  rw [← hu]
  have h1 := pow_le_pow_left₀ ha h 2
  have h2 : (J * (p + r) + b) ^ 2 ≤ 3 * ((J : ℝ) ^ 2 * p ^ 2 + (J : ℝ) ^ 2 * r ^ 2 + b ^ 2) := by
    nlinarith only [sq_nonneg ((J : ℝ) * p - J * r), sq_nonneg ((J : ℝ) * p - b), sq_nonneg ((J : ℝ) * r - b)]
  have h3 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg (J : ℝ))
  have h4 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (J : ℝ))
  linarith only [h1, h2, h3, h4, hb2]

/-! ## The overlap lemma -/

/-- **The overlap lemma on an eigenvector of `regionV (R ∪ S)`**, in terms of the number `g`. -/
theorem exists_norm_sq_overlap_eigenvector_le : ∃ (C : ℝ) (J : ℕ), 1 ≤ C ∧ 1 ≤ J ∧ ∀ {n q t : ℕ} {α : Type} [Fintype α]
    [DecidableEq α] {R S : Finset (Fin n)}, 2 ≤ q → (R ∩ S).Nonempty → ∀ {τ v lam g : ℝ}, 0 ≤ τ → 0 ≤ v → 0 ≤ lam →
      (q : ℝ) ≤ g → 8 ≤ g → (1 + τ) * (1 + v) ^ (68 * J) * g ^ (68 * J) = 1 + lam → ∀ {x : OpSpace n q t α},
        regionV q t α (R ∪ S) x = (lam : ℂ) • x → regionVLow q t α S v x = x →
          ‖regionVLow q t α R τ x‖ ^ 2 ≤ C * g⁻¹ ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨C, m₀, hC, hm₀, hstep⟩ := exists_norm_regionVLow_step_le
  obtain ⟨J, hJ⟩ : ∃ J, J = 320 * m₀ := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by omega
  refine ⟨192 * (J : ℝ) ^ 2 + 6 * C * (J : ℝ) ^ 2 + 1200, J, ?_, hJ1, ?_⟩
  · have h1 : 0 ≤ C * (J : ℝ) ^ 2 := mul_nonneg (by linarith only [hC]) (sq_nonneg _)
    linarith only [h1, sq_nonneg (J : ℝ)]
  intro n q t α _ _ R S hq hRS τ v lam g hτ hv hlam hqg hg hYg x hx hxS
  obtain ⟨k, hk⟩ := hRS
  obtain ⟨hkR, hkS⟩ := Finset.mem_inter.1 hk
  have hq1 : 1 ≤ q := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  -- the variables `T = 1 + τ`, `V = 1 + v`, `Y = 1 + lam` and `y = Y^(1/N)`
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + τ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + v := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by linarith only [hT, hτ]
  have hV1 : 1 ≤ V := by linarith only [hV, hv]
  have hg1 : 1 ≤ g := by linarith only [hg]
  have hg0 : 0 < g := by linarith only [hg]
  have hV0 : 0 < V := by linarith only [hV1]
  have hT0 : 0 < T := by linarith only [hT1]
  rw [← hT, ← hV] at hYg
  have hN0 : 68 * J ≠ 0 := by omega
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ (68 * J) = 1 + lam :=
    ⟨(1 + lam) ^ (((68 * J : ℕ) : ℝ)⁻¹), Real.rpow_nonneg (by linarith only [hlam]) _,
      Real.rpow_inv_natCast_pow (by linarith only [hlam]) hN0⟩
  rw [← hy] at hYg
  have hgy : g ≤ y := by
    refine le_of_pow_le_pow_left₀ hN0 hy0 ?_
    rw [← hYg]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hV1))
  have hVy : V ≤ y := by
    refine le_of_pow_le_pow_left₀ hN0 hy0 ?_
    rw [← hYg]
    calc V ^ (68 * J) = 1 * V ^ (68 * J) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hT1 (by positivity)) (one_le_pow₀ hg1) zero_le_one (by positivity)
  have hy1 : 1 ≤ y := hg1.trans hgy
  have hqy : (q : ℝ) ≤ y := hqg.trans hgy
  have hY : g ≤ y ^ (68 * J) := hgy.trans (le_self_pow₀ hy1 hN0)
  -- the size of the portions
  obtain ⟨a, ha1, ha2⟩ := exists_nat_pow_near (one_le_pow₀ hy1 : (1 : ℝ) ≤ y ^ 1360)
    (by linarith only [hq2] : (1 : ℝ) < q)
  have ha : 1 ≤ a := by
    by_contra h0
    have h1 : a = 0 := by omega
    rw [h1, zero_add, pow_one] at ha2
    exact absurd (hqy.trans (le_self_pow₀ hy1 (by norm_num))) (not_le.2 ha2)
  have ha3 : y ^ 1359 ≤ (q : ℝ) ^ a := by
    have h1 : y ^ 1359 * y ≤ (q : ℝ) ^ a * y := by
      calc y ^ 1359 * y = y ^ 1360 := by ring
        _ ≤ (q : ℝ) ^ (a + 1) := ha2.le
        _ = (q : ℝ) ^ a * q := pow_succ _ _
        _ ≤ (q : ℝ) ^ a * y := mul_le_mul_of_nonneg_left hqy (by positivity)
    exact le_of_mul_le_mul_right h1 (by linarith only [hy1])
  -- the thresholds and the angle
  obtain ⟨G, hG⟩ : ∃ G, G = g ^ 17 * V ^ 16 := ⟨_, rfl⟩
  have hGg : g ≤ G := by
    rw [hG]
    exact (le_self_pow₀ hg1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hV1))
  have hG1 : 1 ≤ G := hg1.trans hGg
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = max T (y ^ (17 * J)) := ⟨_, rfl⟩
  have hT₀1 : 1 ≤ T₀ := by
    rw [hT₀]
    exact hT1.trans (le_max_left _ _)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun j => T₀ * G ^ j := ⟨_, rfl⟩
  have hLj : ∀ j, L j = T₀ * G ^ j := fun j => by rw [hL]
  have hLs : ∀ j, L (j + 1) = L j * G := fun j => by
    rw [hLj, hLj, pow_succ, mul_assoc]
  have hL1 : ∀ j, T₀ ≤ L j := fun j => by
    rw [hLj]
    exact le_mul_of_one_le_right (by linarith only [hT₀1]) (one_le_pow₀ hG1)
  have hθ0 : 0 < (g * V)⁻¹ := inv_pos.2 (mul_pos hg0 hV0)
  have hθ1 : (g * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hg1 hV1)
  obtain ⟨d, hd⟩ : ∃ d, d = ⌊v⌋₊ := ⟨_, rfl⟩
  have hdV : (d : ℝ) ≤ V := by
    have h1 : (d : ℝ) ≤ v := by
      rw [hd]
      exact Nat.floor_le hv
    linarith only [h1, hV]
  have hlow : hsCLM (regionLow d t S α) x = x := by
    have h1 := DFunLike.congr_fun (regionLow_mul_regionVLow (t := t) (α := α) hq1 S (s := d) (τ := v) (by
      rw [hd]
      exact Nat.lt_floor_add_one v)) x
    change hsCLM (regionLow d t S α) (regionVLow q t α S v x) = regionVLow q t α S v x at h1
    rwa [hxS] at h1
  -- the condition on the thresholds
  have hcond : ∀ j, (y ^ 1363) ^ m₀ ≤ L (j + 1) - 1 := fun j => by
    have h1 : (y ^ 1363) ^ m₀ ≤ T₀ := by
      rw [hT₀, ← pow_mul]
      exact (pow_le_pow_right₀ hy1 (by omega)).trans (le_max_right _ _)
    have h2 : L j * 2 ≤ L j * G :=
      mul_le_mul_of_nonneg_left (by linarith only [hg, hGg]) (by linarith only [hL1 j, hT₀1])
    rw [hLs]
    linarith only [h1, h2, hL1 j, hT₀1]
  -- the chain
  obtain ⟨B, hB, hBc, hchain⟩ := exists_portions_le (x := x) hkR hkS ha (T := fun j => L j - 1)
    (ε := 8 / g + √((2 * C / g) ^ (1 / 1024 : ℝ)))
    (fun j => by
      change L j - 1 ≤ L (j + 1) - 1
      rw [hLs]
      have h1 : L j ≤ L j * G := le_mul_of_one_le_right (by linarith only [hL1 j, hT₀1]) hG1
      linarith only [h1])
    (add_nonneg (by positivity) (Real.sqrt_nonneg _))
    (fun Q K B j hQ hKB hK hBn hsub hcard => by
      have h1 : ((q : ℝ) ^ (K ∪ B).card / (g * V)⁻¹) ^ m₀ ≤ L (j + 1) - 1 := by
        refine le_trans (pow_le_pow_left₀ (by positivity) ?_ m₀) (hcond j)
        calc (q : ℝ) ^ (K ∪ B).card / (g * V)⁻¹ = (q : ℝ) ^ (K ∪ B).card * (g * V) := by rw [div_inv_eq_mul]
          _ ≤ (y ^ 1360 * y) * (y * y) := by
            refine mul_le_mul ?_ (mul_le_mul hgy hVy hV0.le hy0) (by positivity) (by positivity)
            calc (q : ℝ) ^ (K ∪ B).card ≤ (q : ℝ) ^ (a + 1) :=
                  pow_le_pow_right₀ (by linarith only [hq2]) hcard
              _ = (q : ℝ) ^ a * q := pow_succ _ _
              _ ≤ y ^ 1360 * y := mul_le_mul ha1 hqy hq0.le (by positivity)
          _ = y ^ 1363 := by ring
      refine (hstep (τ := L j - 1) hQ hKB hq hK hBn hsub hθ0 hθ1 (by linarith only [hL1 j, hT₀1]) h1 hlow).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h2 := step_error_le (C := C) (T := L j) (V := V) (g := g) (d := d) (s := 1 / 1024) hC
        (hT₀1.trans (hL1 j)) hV1 (by linarith only [hg]) hdV (by norm_num)
      rw [← hG, ← hLs] at h2
      rwa [add_sub_cancel]) J
  -- the last threshold
  have hlast : g * L J ≤ 1 + lam := by
    rw [hLj, hT₀, hG, ← hy]
    exact mul_threshold_le hJ1 hT1 hV1 hg1 hgy hVy hYg
  have hY2 : 1 + lam ≤ 2 * lam := by
    rw [hy] at hY
    linarith only [hY, hg]
  have hLJ := (hT₀1.trans (hL1 J))
  obtain ⟨b, hb⟩ : ∃ b, b = ‖regionVLow q t α (R ∪ B) (L J - 1) x‖ := ⟨_, rfl⟩
  have hb2 : b ^ 2 ≤ 400 / g * ‖x‖ ^ 2 := by
    rcases le_or_gt (S \ R).card (J * a) with hle | hlt
    · -- the region is `R ∪ S`
      have h1 : B = S \ R := Finset.eq_of_subset_of_card_le hB (by rw [hBc, min_eq_right hle])
      have h2 : R ∪ B = R ∪ S := by rw [h1, Finset.union_sdiff_self_eq_union]
      have h3 : L J - 1 < lam := by
        have h4 : 2 * L J ≤ g * L J := mul_le_mul_of_nonneg_right (by linarith only [hg]) (by linarith only [hLJ])
        linarith only [h4, hlast, hY2, hLJ]
      have h4 : b = 0 := by
        rw [hb, h2, norm_eq_zero]
        exact Rqc.specLow_apply_of_lt (isSelfAdjoint_regionV _) hx h3
      rw [h4, sq, mul_zero]
      positivity
    · -- the common part is large
      rw [min_eq_left hlt.le] at hBc
      have hBS : B ⊆ S := hB.trans Finset.sdiff_subset
      have hU : R ∪ B ∪ S = R ∪ S := by
        rw [Finset.union_assoc, Finset.union_eq_right.2 hBS]
      have hcard : (1 + lam) ^ 4 ≤ (q : ℝ) ^ ((R ∪ B) ∩ S).card := by
        have h1 : J * a ≤ ((R ∪ B) ∩ S).card := by
          rw [← hBc]
          exact Finset.card_le_card (Finset.subset_inter Finset.subset_union_right hBS)
        calc (1 + lam) ^ 4 = y ^ (68 * J * 4) := by rw [← hy, ← pow_mul]
          _ ≤ y ^ (1359 * J) := pow_le_pow_right₀ hy1 (by omega)
          _ = (y ^ 1359) ^ J := pow_mul _ _ _
          _ ≤ ((q : ℝ) ^ a) ^ J := pow_le_pow_left₀ (by positivity) ha3 J
          _ = (q : ℝ) ^ (J * a) := by rw [← pow_mul, mul_comm a J]
          _ ≤ _ := pow_le_pow_right₀ (by linarith only [hq2]) h1
      have h1 := norm_sq_regionVLow_last_le hq1 (R := R ∪ B) (S := S) hLJ hv hlam hcard (by rw [hU]; exact hx) hxS
      have h2 : b ≤ ‖regionVLow q t α (R ∪ B) (L J) x‖ := by
        rw [hb]
        exact norm_regionVLow_apply_mono _ (by linarith only []) x
      have h3 := pow_le_pow_left₀ (by rw [hb]; exact norm_nonneg _) h2 2
      -- all terms are at most `Y / g`
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 + lam) / g := ⟨_, rfl⟩
      have hZL : L J ≤ Z := by
        rw [hZ, le_div_iff₀ hg0]
        linarith only [hlast]
      have hZy : y ≤ Z := by
        rw [hZ, le_div_iff₀ hg0, ← hy]
        calc y * g ≤ y * y := mul_le_mul_of_nonneg_left hgy hy0
          _ = y ^ 2 := (sq y).symm
          _ ≤ y ^ (68 * J) := pow_le_pow_right₀ hy1 (by omega)
      have h4 : L J / 4 + v + 48 ≤ 50 * Z := by linarith only [hZL, hZy, hVy, hV, hy1]
      have h5 : lam * b ^ 2 ≤ 4 * (50 * Z) * ‖x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left h3 hlam).trans (h1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (sq_nonneg _)))
      have hlam0 : 0 < lam := by linarith only [hY2, hlam]
      have h6 : 200 * Z ≤ lam * (400 / g) := by
        rw [hZ, ← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hY2]) hg0.le
      refine le_of_mul_le_mul_left ?_ hlam0
      calc lam * b ^ 2 ≤ 200 * Z * ‖x‖ ^ 2 := h5.trans_eq (by ring)
        _ ≤ lam * (400 / g) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
        _ = _ := by ring
  -- the sum of all errors
  have hstart : ‖regionVLow q t α R τ x‖ ≤ ‖regionVLow q t α R (L 0 - 1) x‖ :=
    norm_regionVLow_apply_mono R (by
      have h1 : T ≤ T₀ := by
        rw [hT₀]
        exact le_max_left _ _
      linarith only [h1, hL1 0, hT]) x
  rcases eq_or_ne x 0 with hx0 | hx0
  · rw [hx0, map_zero, norm_zero]
    simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 : ‖regionVLow q t α R τ x‖ / ‖x‖ ≤ J * (8 / g + √((2 * C / g) ^ (1 / 1024 : ℝ))) + b / ‖x‖ := by
    rw [div_le_iff₀ hxn, add_mul, div_mul_cancel₀ _ hxn.ne', hb]
    exact hstart.trans hchain
  have h2 := total_error_le hC hg1 (by norm_num) (by norm_num) (div_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg (by rw [hb]; exact norm_nonneg _) (norm_nonneg _)) h1
    (by rw [div_pow, div_le_iff₀ (pow_pos hxn 2)]; exact hb2)
  rwa [div_pow, div_le_iff₀ (pow_pos hxn 2)] at h2

/-- A bound for eigenvectors of `regionV W` is a bound for the norm, for operators that commute with `regionV W`. -/
theorem norm_sq_mul_one_sub_regionVLow_le {W : Finset (Fin n)} {K : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    (hK : Commute K (regionV q t α W)) {w β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ (lam : ℝ) (y : OpSpace n q t α), y ≠ 0 → regionV q t α W y = (lam : ℂ) • y → w < lam →
      ‖K y‖ ^ 2 ≤ β * ‖y‖ ^ 2) : ‖K * (1 - regionVLow q t α W w)‖ ^ 2 ≤ β := by
  obtain ⟨F, hF⟩ : ∃ F, F = K * (1 - regionVLow q t α W w) := ⟨_, rfl⟩
  have hVs := isSelfAdjoint_regionV (q := q) (t := t) (α := α) W
  have hFV : Commute F (regionV q t α W) := by
    rw [hF]
    exact hK.mul_left ((Commute.one_left _).sub_left
      (commute_regionVLow_of_commute (Commute.refl _) w).symm)
  have hFV' : Commute (star F) (regionV q t α W) := by
    have h1 := congrArg star hFV.eq
    rw [star_mul, star_mul, hVs.star_eq] at h1
    exact h1.symm
  have hform : ∀ y, (⟪y, (star F * F) y⟫_ℂ).re = ‖F y‖ ^ 2 := fun y => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hone : ∀ y : OpSpace n q t α, (β • (1 : OpSpace n q t α →L[ℂ] OpSpace n q t α)) y = ((β : ℝ) : ℂ) • y :=
    fun _ => rfl
  have key : ∀ y, ‖F y‖ ^ 2 ≤ β * ‖y‖ ^ 2 := fun y => by
    have h1 := Rqc.re_inner_le_of_eigenvectors (S := star F * F)
      (T := β • (1 : OpSpace n q t α →L[ℂ] OpSpace n q t α)) hVs (IsSelfAdjoint.star_mul_self F)
      ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)) (hFV'.mul_left hFV) ((Commute.one_left _).smul_left _)
      (fun lam z hz0 hz => by
        rw [hform, Rqc.re_inner_of_eigenvector (hone z)]
        have h2 : F z = K (z - regionVLow q t α W w z) := by
          rw [hF]
          rfl
        rw [h2]
        by_cases hlam : lam ≤ w
        · rw [show regionVLow q t α W w z = z from Rqc.specLow_apply_of_le hVs hz hlam, sub_self, map_zero, norm_zero]
          have h3 := mul_nonneg hβ (sq_nonneg ‖z‖)
          linarith only [h3]
        · rw [show regionVLow q t α W w z = 0 from Rqc.specLow_apply_of_lt hVs hz (not_le.1 hlam), sub_zero]
          exact h lam z hz0 hz (not_le.1 hlam)) y
    rwa [hform, Rqc.re_inner_of_eigenvector (hone y)] at h1
  rw [← hF]
  have h1 : ‖F‖ ≤ √β := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hβ]
    exact key y
  calc ‖F‖ ^ 2 ≤ √β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = β := Real.sq_sqrt hβ

/-- **The overlap lemma.** The exponents `C₃` and `c` are absolute, `C` depends on `q` only. -/
theorem exists_norm_overlap_le : ∃ C₃ c : ℝ, 0 ≤ C₃ ∧ 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {R S : Finset (Fin n)}, (R ∩ S).Nonempty → ∀ τ v w : ℝ, 0 ≤ τ → 0 ≤ v → 0 ≤ w →
      ‖regionVLow q t α R τ * regionVLow q t α S v * (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤
        C * ((1 + τ) * (1 + v) ^ C₃ / (1 + w)) ^ c := by
  obtain ⟨C, J, hC, hJ, hmain⟩ := exists_norm_sq_overlap_eigenvector_le
  have hN : 68 * J ≠ 0 := by omega
  obtain ⟨N, hN'⟩ : ∃ N, N = 68 * J := ⟨_, rfl⟩
  rw [← hN'] at hN
  have hNR : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
  refine ⟨N, (N : ℝ)⁻¹ * (1 / 1024), Nat.cast_nonneg _, mul_pos hNR (by norm_num), fun q hq => ?_⟩
  refine ⟨C + (8 + q), by linarith only [hC, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)],
    fun {n t} α _ _ {R S} hRS τ v w hτ hv hw => ?_⟩
  have h1τ : 0 < 1 + τ := by linarith only [hτ]
  have h1v : 0 < 1 + v := by linarith only [hv]
  have h1w : 0 < 1 + w := by linarith only [hw]
  have hD0 : 0 < (1 + τ) * (1 + v) ^ N := mul_pos h1τ (pow_pos h1v _)
  have hc0 : 0 ≤ (N : ℝ)⁻¹ * (1 / 1024) := mul_nonneg hNR.le (by norm_num)
  have hC0 : 0 ≤ C + (8 + q) := by linarith only [hC, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  rw [Real.rpow_natCast]
  have hcomm : Commute (regionVLow q t α R τ * regionVLow q t α S v) (regionV q t α (R ∪ S)) :=
    (commute_regionVLow_of_commute (commute_regionV (Or.inr (Or.inl Finset.subset_union_left))) τ).symm.mul_left
      (commute_regionVLow_of_commute (commute_regionV (Or.inr (Or.inl Finset.subset_union_right))) v).symm
  refine norm_sq_mul_one_sub_regionVLow_le hcomm
    (mul_nonneg hC0 (Real.rpow_nonneg (div_nonneg hD0.le h1w.le) _)) fun lam y _ hy hlam => ?_
  have hlam0 : 0 ≤ lam := hw.trans hlam.le
  have h1l : 0 < 1 + lam := by linarith only [hlam0]
  -- the part of `y` with `regionV S ≤ v`
  obtain ⟨x, hx⟩ : ∃ x, x = regionVLow q t α S v y := ⟨_, rfl⟩
  have hPS := isStarProjection_regionVLow (q := q) (t := t) (α := α) S v
  have hxS : regionVLow q t α S v x = x := by
    rw [hx]
    exact DFunLike.congr_fun hPS.isIdempotentElem.eq y
  have hxV : regionV q t α (R ∪ S) x = (lam : ℂ) • x := by
    rw [hx]
    exact Rqc.apply_eigenvector_of_commute
      (commute_regionVLow_of_commute (commute_regionV (Or.inr (Or.inl Finset.subset_union_right))) v).symm hy
  have hxy : ‖x‖ ≤ ‖y‖ := by
    rw [hx]
    exact Rqc.norm_apply_le_of_isStarProjection hPS y
  -- the number `g`
  obtain ⟨r, hr⟩ : ∃ r, r = (1 + lam) / ((1 + τ) * (1 + v) ^ N) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos h1l hD0
  obtain ⟨g, hg⟩ : ∃ g, g = r ^ (N : ℝ)⁻¹ := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    exact Real.rpow_pos_of_pos hr0 _
  have hgN : g ^ N = r := by
    rw [hg]
    exact Real.rpow_inv_natCast_pow hr0.le hN
  have hgs : g⁻¹ ^ (1 / 1024 : ℝ) ≤ ((1 + τ) * (1 + v) ^ N / (1 + w)) ^ ((N : ℝ)⁻¹ * (1 / 1024)) := by
    have h1 : g⁻¹ ^ (1 / 1024 : ℝ) = ((1 + τ) * (1 + v) ^ N / (1 + lam)) ^ ((N : ℝ)⁻¹ * (1 / 1024)) := by
      rw [hg, ← Real.inv_rpow hr0.le, ← Real.rpow_mul (inv_nonneg.2 hr0.le), hr, inv_div]
    rw [h1]
    refine Real.rpow_le_rpow (div_nonneg hD0.le h1l.le) ?_ hc0
    exact div_le_div_of_nonneg_left hD0.le h1w (by linarith only [hlam])
  have hgs0 : 0 ≤ g⁻¹ ^ (1 / 1024 : ℝ) := Real.rpow_nonneg (inv_nonneg.2 hg0.le) _
  have hfin : ‖regionVLow q t α R τ x‖ ^ 2 ≤ (C + (8 + q)) * g⁻¹ ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
    by_cases hlarge : (8 : ℝ) + q ≤ g
    · have h1 := hmain hq hRS hτ hv hlam0 (g := g) (by linarith only [hlarge])
        (by linarith only [hlarge, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
        (by rw [← hN', hgN, hr, mul_comm, div_mul_cancel₀ _ hD0.ne']) hxV hxS
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hgs0) (sq_nonneg _))
      linarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    · -- the bound is trivial
      have h8 : (1 : ℝ) ≤ 8 + q := by linarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
      have h1 : g ^ (1 / 1024 : ℝ) ≤ 8 + q := by
        calc g ^ (1 / 1024 : ℝ) ≤ (8 + q : ℝ) ^ (1 / 1024 : ℝ) :=
              Real.rpow_le_rpow hg0.le (not_le.1 hlarge).le (by norm_num)
          _ ≤ (8 + q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h8 (by norm_num)
          _ = 8 + q := Real.rpow_one _
      have h2 : 1 ≤ (8 + q) * g⁻¹ ^ (1 / 1024 : ℝ) := by
        rw [Real.inv_rpow hg0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hg0 _)]
        exact h1
      have h3 : 1 ≤ (C + (8 + q)) * g⁻¹ ^ (1 / 1024 : ℝ) := by
        have h4 := mul_nonneg (by linarith only [hC] : (0 : ℝ) ≤ C) hgs0
        linarith only [h2, h4]
      have h4 := pow_le_pow_left₀ (norm_nonneg _)
        (Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow (q := q) (t := t) (α := α) R τ) x) 2
      exact h4.trans (le_mul_of_one_le_left (sq_nonneg _) h3)
  have hKy : (regionVLow q t α R τ * regionVLow q t α S v) y = regionVLow q t α R τ x := by
    rw [hx]
    rfl
  rw [hKy]
  calc ‖regionVLow q t α R τ x‖ ^ 2 ≤ (C + (8 + q)) * g⁻¹ ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := hfin
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hgs hC0) (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg _)
      (mul_nonneg hC0 (Real.rpow_nonneg (div_nonneg hD0.le h1w.le) _))

end StrongKDesign

end
