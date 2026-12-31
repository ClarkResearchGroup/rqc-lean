import Misc.Designs.Sharpenings.MatchingStrongAdditive.ConeProduct

/-!
# Local operators at random positions in a smooth state

Let `y` be a positive operator with `y ≤ c`, and let `g` be an effect on a few sites with a small normalized trace `κ`. If the sites
of `g` are placed at random, then `g` has a small expectation in `y`: many disjoint copies of `g` cannot all have a large
expectation, because the measurement of each of them would use up part of the bound `y ≤ c`. No symmetry of `y` is needed, and the
number of copies has to exceed `log (c D / tr y)` only, where `D` is the dimension.

## Main results

* `sum_disjoint_le`: the sum of the expectations of `m` effects on disjoint sets is at most `p log (c D / p) + e κ m p`, `p = tr y`;
* `fixAvg_effect_le`: the average over the positions;
* `fixAvg_prod_le_of_smooth`: the average of a product of effects on disjoint sets.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd

variable {n q p p' : ℕ}

/-! ## One effect -/

theorem re_tr_nonneg {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.1 hP.trace_nonneg).1

theorem trace_eq_ofReal_re {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ} (hP : P.PosSemidef) : P.trace = (P.trace.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.1 hP.trace_nonneg).2.symm

theorem re_trace_mul_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {R y : Matrix ι ι ℂ} {c : ℝ} (hR : R.PosSemidef)
    (h : (c • (1 : Matrix ι ι ℂ) - y).PosSemidef) : (R * y).trace.re ≤ c * R.trace.re := by
  have h1 := Rqc.re_trace_mul_nonneg hR h
  have h2 : (R * (c • (1 : Matrix ι ι ℂ) - y)).trace.re = c * R.trace.re - (R * y).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul]
  rw [h2] at h1
  linarith only [h1]

theorem siteShift_smul_one_sub (ν : Equiv.Perm (Fin n)) (c : ℝ) (y : SecOp n q p p' Unit) :
    siteShift ν (c • (1 : SecOp n q p p' Unit) - y) = c • (1 : SecOp n q p p' Unit) - siteShift ν y := by
  have h : siteShift ν (c • (1 : SecOp n q p p' Unit) - y) = c • siteShift ν (1 : SecOp n q p p' Unit) - siteShift ν y := rfl
  rw [h, siteShift_one_op]

theorem siteShift_one_sub (ν : Equiv.Perm (Fin n)) (y : SecOp n q p p' Unit) :
    siteShift ν (1 - y) = 1 - siteShift ν y := by
  have h : siteShift ν (1 - y) = siteShift ν (1 : SecOp n q p p' Unit) - siteShift ν y := rfl
  rw [h, siteShift_one_op]

/-- An operator on `W` becomes a multiple of the identity when the sites of `W` are depolarized. -/
theorem depW_self_of_actsOn (hq : 1 ≤ q) {W : Finset (Fin n)} {g : SecOp n q p p' Unit} (hW : ActsOn p p' Unit W g) :
    depW W g = (g.trace / (Fintype.card (PReg n q p p' × Unit) : ℂ)) • (1 : SecOp n q p p' Unit) := by
  have h1 : depW W g = depW Finset.univ g := by
    have h2 := depW_depW hq W Wᶜ g
    rwa [(actsOn_iff_depW hq).1 hW, Finset.union_compl] at h2
  obtain ⟨a, ha⟩ : ∃ a : ℂ, depW Finset.univ g = a • (1 : SecOp n q p p' Unit) := by
    refine ⟨((q : ℂ) ^ (n * (p + p')))⁻¹ * (g.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit)).trace, ?_⟩
    rw [depW_def, Ops.depol_univ_eq]
    ext x y
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply]
    congr 1
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  have h3 : g.trace = a * Fintype.card (PReg n q p p' × Unit) := by
    rw [← (isCondExp_depW (q := q) (p := p) (p' := p') hq W).trace g, h1, ha, trace_smul, trace_one, smul_eq_mul]
  have h4 : (Fintype.card (PReg n q p p' × Unit) : ℂ) ≠ 0 := by
    have : NeZero q := ⟨by omega⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h1, ha, h3, mul_div_cancel_right₀ _ h4]

/-- **The operator after a successful measurement of `g`**: it is bounded by the normalized trace of `g` times the old bound. -/
theorem exists_measured_le (hq : 1 ≤ q) {W : Finset (Fin n)} {g y : SecOp n q p p' Unit} (hg : g.PosSemidef)
    (hW : ActsOn p p' Unit W g) (hy : y.PosSemidef) {c κ : ℝ} (hc : 0 ≤ c)
    (hyc : (c • (1 : SecOp n q p p' Unit) - y).PosSemidef)
    (hκ : g.trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) :
    ∃ y' : SecOp n q p p' Unit, y'.PosSemidef ∧ ((κ * c) • (1 : SecOp n q p p' Unit) - y').PosSemidef ∧
      y'.trace.re = (g * y).trace.re ∧
      ∀ (W' : Finset (Fin n)) (h : SecOp n q p p' Unit), Disjoint W W' → ActsOn p p' Unit W' h →
        (h * y').trace = (h * g * y).trace := by
  have hF := isCondExp_depW (q := q) (p := p) (p' := p') hq W
  have hcomm : ∀ Y : SecOp n q p p' Unit, depW W Y = Y → Commute g Y := by
    intro Y hY
    have hYa : ActsOn p p' Unit Wᶜ Y := (actsOn_iff_depW hq).2 (by rw [compl_compl]; exact hY)
    exact ActsOn.commute_of_disjoint disjoint_compl_right hW hYa
  have hherm : (depW W (g * y)).IsHermitian := by
    show (depW W (g * y))ᴴ = depW W (g * y)
    have h1 : (g * y)ᴴ = y * g := by rw [conjTranspose_mul, hg.isHermitian.eq, hy.isHermitian.eq]
    rw [← hF.map_conjTranspose, h1]
    exact (hF.map_mul_comm hcomm y).symm
  have h1 : ∀ Z : SecOp n q p p' Unit, (Z * depW W (g * y)).trace = (depW W Z * g * y).trace := fun Z => by
    rw [← hF.trace_mul, Matrix.mul_assoc]
  have h2 : ∀ Z : SecOp n q p p' Unit, Z.PosSemidef → (depW W Z * g).PosSemidef := fun Z hZ =>
    Rqc.posSemidef_mul_of_commute (hF.posSemidef _ hZ) hg (hcomm _ (hF.idem Z)).symm
  have hD : (0 : ℝ) < Fintype.card (PReg n q p p' × Unit) := by
    have : NeZero q := ⟨by omega⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  refine ⟨depW W (g * y), relSandwich_posSemidef_of_trace hherm fun Z hZ => ?_,
    relSandwich_posSemidef_of_trace ?_ fun Z hZ => ?_, by rw [hF.trace], fun W' h hd hh => ?_⟩
  · rw [h1]
    exact Rqc.re_trace_mul_nonneg (h2 Z hZ) hy
  · refine Matrix.IsHermitian.sub ?_ hherm
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  · have h3 := re_trace_mul_le_of_le (h2 Z hZ) hyc
    have h4 : (depW W Z * g).trace.re = g.trace.re / Fintype.card (PReg n q p p' × Unit) * Z.trace.re := by
      rw [hF.trace_mul, depW_self_of_actsOn hq hW, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
      have h5 : g.trace = (g.trace.re : ℂ) := trace_eq_ofReal_re hg
      rw [h5, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hZ0 : 0 ≤ Z.trace.re := re_tr_nonneg hZ
    have h6 : g.trace.re / Fintype.card (PReg n q p p' × Unit) ≤ κ := (div_le_iff₀ hD).2 hκ
    have h7 : c * (depW W Z * g).trace.re ≤ κ * c * Z.trace.re := by
      rw [h4]
      calc c * (g.trace.re / Fintype.card (PReg n q p p' × Unit) * Z.trace.re)
          ≤ c * (κ * Z.trace.re) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 hZ0) hc
        _ = κ * c * Z.trace.re := by ring
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul, h1]
    linarith only [h3, h7]
  · rw [← hF.trace_mul, depW_of_disjoint hq hd hh, Matrix.mul_assoc]

/-! ## Effects on disjoint sets -/

/-- The entropy inequality for one measurement with the outcome weights `s` and `p - s`. -/
theorem measured_scalar_le {Λ κ s p : ℝ} (hΛ : 0 < Λ) (hκ : 0 < κ) (hs : 0 ≤ s) (hsp : s ≤ p) :
    s * Real.log (κ * Λ / s) + (p - s) * Real.log (Λ / (p - s)) + s ≤ p * Real.log (Λ / p) + Real.exp 1 * κ * p := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]
    have h1 : 0 ≤ Real.exp 1 * κ * p := by
      have : 0 ≤ p := hs.trans hsp
      positivity
    simp only [zero_mul, sub_zero, zero_add, add_zero]
    linarith only [h1]
  have hp : 0 < p := h0.trans_le hsp
  have h1 : s * Real.log (κ * Λ / s) + s ≤ s * Real.log (Λ / p) + (Real.exp 1 * κ * p - s) := by
    have e1 : κ * Λ / s = Λ / p * (κ * p / s) := by field_simp
    have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 * (κ * p / s) by positivity)
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h2
    rw [e1, Real.log_mul (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 hs
    have e2 : s * (Real.exp 1 * (κ * p / s) - 1) = Real.exp 1 * κ * p - s := by field_simp
    rw [e2] at h3
    linarith only [h3]
  have h2 : (p - s) * Real.log (Λ / (p - s)) ≤ (p - s) * Real.log (Λ / p) + s := by
    rcases (sub_nonneg.2 hsp).eq_or_lt with h3 | h3
    · rw [← h3]
      simp only [zero_mul, zero_add]
      exact hs
    · have e1 : Λ / (p - s) = Λ / p * (p / (p - s)) := by field_simp
      have h4 := Real.log_le_sub_one_of_pos (show 0 < p / (p - s) by positivity)
      rw [e1, Real.log_mul (by positivity) (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h4 h3.le
      have e2 : (p - s) * (p / (p - s) - 1) = s := by
        field_simp
        ring
      rw [e2] at h5
      linarith only [h5]
  linarith only [h1, h2]

/-- **Effects on disjoint sets.** Their expectations in `y ≤ c` add up to at most `p log (c D / p) + e κ m p`. -/
theorem sum_disjoint_le (hq : 1 ≤ q) {κ : ℝ} (hκ : 0 < κ) (m : ℕ) : ∀ (W : Fin m → Finset (Fin n))
    (g : Fin m → SecOp n q p p' Unit) (c : ℝ) (y : SecOp n q p p' Unit), (∀ l, (g l).PosSemidef) →
    (∀ l, (1 - g l).PosSemidef) → (∀ l, ActsOn p p' Unit (W l) (g l)) → (∀ l l', l ≠ l' → Disjoint (W l) (W l')) →
    (∀ l, (g l).trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) → 0 < c → y.PosSemidef →
    (c • (1 : SecOp n q p p' Unit) - y).PosSemidef →
    ∑ l, (g l * y).trace.re ≤ y.trace.re * Real.log (c * Fintype.card (PReg n q p p' × Unit) / y.trace.re) +
      m * (Real.exp 1 * κ * y.trace.re) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (PReg n q p p' × Unit) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    have : NeZero q := ⟨by omega⟩
    rw [hD]
    exact Nat.cast_pos.2 Fintype.card_pos
  have h1D : ((1 : SecOp n q p p' Unit)).trace.re = D := by
    rw [trace_one, hD, Complex.natCast_re]
  rw [← hD]
  induction m with
  | zero =>
    intro W g c y _ _ _ _ _ hc hy hyc
    have h0 : 0 ≤ y.trace.re := re_tr_nonneg hy
    have h1 : y.trace.re ≤ c * D := by
      have h2 := re_trace_mul_le_of_le Matrix.PosSemidef.one hyc
      rwa [Matrix.one_mul, h1D] at h2
    rw [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, zero_mul]
    · exact mul_nonneg h0 (Real.log_nonneg ((one_le_div h2).2 h1))
  | succ m ih =>
    intro W g c y hg hg1 hW hdisj htr hc hy hyc
    obtain ⟨y₁, h11, h12, h13, h14⟩ := exists_measured_le hq (hg 0) (hW 0) hy hc.le hyc (by rw [← hD]; exact htr 0)
    have hW1 : ActsOn p p' Unit (W 0) (1 - g 0) := by
      rw [actsOn_iff_depW hq, map_sub, (isCondExp_depW hq _).map_one, (actsOn_iff_depW hq).1 (hW 0)]
    have htr1 : (1 - g 0).trace.re ≤ 1 * D := by
      rw [trace_sub, Complex.sub_re, h1D, one_mul]
      have := re_tr_nonneg (hg 0)
      linarith only [this]
    obtain ⟨y₂, h21, h22, h23, h24⟩ := exists_measured_le hq (hg1 0) hW1 hy hc.le hyc (by rw [← hD]; exact htr1)
    rw [one_mul] at h22
    have hs0 : 0 ≤ (g 0 * y).trace.re := Rqc.re_trace_mul_nonneg (hg 0) hy
    have h2p : ((1 - g 0) * y).trace.re = y.trace.re - (g 0 * y).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
    have hs1 : (g 0 * y).trace.re ≤ y.trace.re := by
      have h3 := Rqc.re_trace_mul_nonneg (hg1 0) hy
      rw [h2p] at h3
      linarith only [h3]
    have hsplit : ∀ l : Fin m, (g l.succ * y).trace.re = (g l.succ * y₁).trace.re + (g l.succ * y₂).trace.re := by
      intro l
      have hd : Disjoint (W 0) (W l.succ) := hdisj 0 l.succ (Fin.succ_ne_zero l).symm
      rw [h14 (W l.succ) _ hd (hW l.succ), h24 (W l.succ) _ hd (hW l.succ), ← Complex.add_re, ← trace_add]
      congr 2
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, add_sub_cancel]
    have hrec : ∀ (c : ℝ) (z : SecOp n q p p' Unit), 0 < c → z.PosSemidef → (c • (1 : SecOp n q p p' Unit) - z).PosSemidef →
        ∑ l : Fin m, (g l.succ * z).trace.re ≤ z.trace.re * Real.log (c * D / z.trace.re) +
          m * (Real.exp 1 * κ * z.trace.re) := fun c z hc hz hzc =>
      ih (fun l => W l.succ) (fun l => g l.succ) c z (fun l => hg l.succ) (fun l => hg1 l.succ) (fun l => hW l.succ)
        (fun l l' hl => hdisj l.succ l'.succ fun h => hl (Fin.succ_injective m h)) (fun l => htr l.succ) hc hz hzc
    have h3 := hrec (κ * c) y₁ (mul_pos hκ hc) h11 h12
    have h4 := hrec c y₂ hc h21 h22
    rw [h13] at h3
    rw [h23, h2p] at h4
    have h5 := measured_scalar_le (mul_pos hc hD0) hκ hs0 hs1
    rw [show κ * (c * D) = κ * c * D by ring] at h5
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun l _ => hsplit l, Finset.sum_add_distrib, Nat.cast_succ]
    linarith only [h3, h4, h5]

/-! ## Random positions -/

/-- There are `M` relabellings that fix `B` and move `W` to disjoint sets. -/
theorem exists_disjoint_moves {b M : ℕ} {B W : Finset (Fin n)} (hW : W.card ≤ b) (hd : Disjoint W B)
    (hn : b * M + B.card ≤ n) : ∃ μ : Fin M → Equiv.Perm (Fin n), (∀ j, ∀ i ∈ B, μ j i = i) ∧
      ∀ j j', j ≠ j' → Disjoint (W.map (μ j).toEmbedding) (W.map (μ j').toEmbedding) := by
  have hc : Fintype.card (Fin M × W) ≤ Fintype.card {i : Fin n // i ∉ B} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have h1 : Fintype.card {i : Fin n // i ∉ B} = n - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [h1]
    have h2 : M * W.card ≤ b * M := by
      rw [mul_comm b M]
      exact Nat.mul_le_mul_left M hW
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have h : ∀ j : Fin M, ∃ μ : Equiv.Perm (Fin n), (∀ i ∈ B, μ i = i) ∧ ∀ (w : Fin n) (hw : w ∈ W), μ w = e (j, ⟨w, hw⟩) := by
    intro j
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin n → Fin n, (∀ (w : Fin n) (hw : w ∈ W), k w = e (j, ⟨w, hw⟩)) ∧ ∀ v, v ∉ W → k v = v :=
      ⟨fun v => if hv : v ∈ W then e (j, ⟨v, hv⟩) else v, fun w hw => dite_eq_left hw, fun v hv => dite_eq_right hv⟩
    have hBW : ∀ v, v ∈ W ∪ B → v ∉ W → v ∈ B := fun v hv hvW => (Finset.mem_union.1 hv).resolve_left hvW
    obtain ⟨μ, hμ⟩ := exists_perm_eqOn (W ∪ B) k fun u hu v hv huv => by
      by_cases huW : u ∈ W
      · by_cases hvW : v ∈ W
        · rw [hk1 u huW, hk1 v hvW] at huv
          have h1 := congrArg Prod.snd (e.injective (Subtype.ext huv))
          exact congrArg Subtype.val h1
        · rw [hk1 u huW, hk2 v hvW] at huv
          exact absurd (hBW v hv hvW) (by rw [← huv]; exact (e (j, ⟨u, huW⟩)).2)
      · by_cases hvW : v ∈ W
        · rw [hk2 u huW, hk1 v hvW] at huv
          exact absurd (hBW u hu huW) (by rw [huv]; exact (e (j, ⟨v, hvW⟩)).2)
        · rwa [hk2 u huW, hk2 v hvW] at huv
    exact ⟨μ, fun i hi => (hμ i (Finset.mem_union_right _ hi)).trans (hk2 i fun hiW => Finset.disjoint_left.1 hd hiW hi),
      fun w hw => (hμ w (Finset.mem_union_left _ hw)).trans (hk1 w hw)⟩
  choose μ h1 h2 using h
  refine ⟨μ, h1, fun j j' hj => Finset.disjoint_left.2 fun v hv hv' => ?_⟩
  obtain ⟨u, hu, huv⟩ := Finset.mem_map.1 hv
  obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hv'
  have h3 : μ j u = μ j' w := huv.trans hwv.symm
  rw [h2 j u hu, h2 j' w hw] at h3
  exact hj (congrArg Prod.fst (e.injective (Subtype.ext h3)))

theorem fixAvg_sum {ι : Type*} [Fintype ι] (B : Finset (Fin n)) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    fixAvg B (fun ν => ∑ i, f i ν) = ∑ i, fixAvg B (f i) := by
  unfold fixAvg
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- **An effect at a random position.** -/
theorem fixAvg_effect_le (hq : 1 ≤ q) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) {b M : ℕ} (hM : 1 ≤ M) {B W : Finset (Fin n)}
    (hWb : W.card ≤ b) (hd : Disjoint W B) (hn : b * M + B.card ≤ n) {g y : SecOp n q p p' Unit} (hg : g.PosSemidef)
    (hg1 : (1 - g).PosSemidef) (hW : ActsOn p p' Unit W g)
    (htr : g.trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) (hy : y.PosSemidef)
    (hyc : (c • (1 : SecOp n q p p' Unit) - y).PosSemidef) :
    fixAvg B (fun ν => (siteShift ν g * y).trace.re) ≤
      y.trace.re * (Real.exp 1 * κ + Real.log (c * Fintype.card (PReg n q p p' × Unit) / y.trace.re) / M) := by
  obtain ⟨μ, hμ, hdis⟩ := exists_disjoint_moves hWb hd hn
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : (M : ℝ) * fixAvg B (fun ν => (siteShift ν g * y).trace.re) =
      fixAvg B fun ν => ∑ j, (siteShift (ν * μ j) g * y).trace.re := by
    rw [fixAvg_sum B fun j ν => (siteShift (ν * μ j) g * y).trace.re,
      Finset.sum_congr rfl fun j _ => fixAvg_mul_right (hμ j) fun ν => (siteShift ν g * y).trace.re, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : fixAvg B (fun ν => ∑ j, (siteShift (ν * μ j) g * y).trace.re) ≤
      fixAvg B fun _ => y.trace.re * Real.log (c * Fintype.card (PReg n q p p' × Unit) / y.trace.re) +
        M * (Real.exp 1 * κ * y.trace.re) := by
    refine fixAvg_mono fun ν _ => ?_
    have h3 : ∀ j, (siteShift (ν * μ j) g * y).trace.re = (siteShift (μ j) g * siteShift ν⁻¹ y).trace.re := fun j => by
      rw [← siteShift_comp, trace_siteShift_mul_eq]
    have h4 : (c • (1 : SecOp n q p p' Unit) - siteShift ν⁻¹ y).PosSemidef := by
      rw [← siteShift_smul_one_sub]
      exact posSemidef_siteShift ν⁻¹ hyc
    have h5 := sum_disjoint_le hq hκ M (fun j => W.map (μ j).toEmbedding) (fun j => siteShift (μ j) g) c (siteShift ν⁻¹ y)
      (fun j => posSemidef_siteShift _ hg) (fun j => by rw [← siteShift_one_sub]; exact posSemidef_siteShift (μ j) hg1) (fun j => actsOn_siteShift hW _) hdis
      (fun j => by rw [trace_siteShift]; exact htr) hc (posSemidef_siteShift _ hy) h4
    rw [trace_siteShift] at h5
    rw [Finset.sum_congr rfl fun j _ => h3 j]
    exact h5
  rw [← h1, fixAvg_const] at h2
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) hM0
  field_simp
  ring

/-- **A product of effects at random positions.** Each factor contributes a factor `x`, up to an error `2 θ`. -/
theorem fixAvg_prod_le_of_smooth (hq : 1 ≤ q) {κ c x θ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hθ : 0 < θ) {b M : ℕ} (hM : 1 ≤ M) (hκx : Real.exp 1 * κ ≤ x / 2)
    (hθx : Real.log (c * Fintype.card (PReg n q p p' × Unit) / θ) / M ≤ x / 2) (m : ℕ) : ∀ (B : Finset (Fin n))
    (W : Fin m → Finset (Fin n)) (g : Fin m → SecOp n q p p' Unit) (y : SecOp n q p p' Unit), (∀ l, (g l).PosSemidef) →
    (∀ l, (1 - g l).PosSemidef) → (∀ l, ActsOn p p' Unit (W l) (g l)) → (∀ l, (W l).card ≤ b) →
    (∀ l, Disjoint (W l) B) → (∀ l l', l ≠ l' → Disjoint (W l) (W l')) →
    (∀ l, (g l).trace.re ≤ κ * Fintype.card (PReg n q p p' × Unit)) → b * M + B.card + b * m ≤ n → y.PosSemidef →
    (c • (1 : SecOp n q p p' Unit) - y).PosSemidef →
    fixAvg B (fun ν => ((List.ofFn fun l => siteShift ν (g l)).prod * y).trace.re) ≤
      x ^ m * y.trace.re + 2 * θ * (1 - x ^ m) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card (PReg n q p p' × Unit) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    have : NeZero q := ⟨by omega⟩
    rw [hD]
    exact Nat.cast_pos.2 Fintype.card_pos
  have h1D : ((1 : SecOp n q p p' Unit)).trace.re = D := by
    rw [trace_one, hD, Complex.natCast_re]
  rw [← hD] at hθx ⊢
  induction m with
  | zero =>
    intro B W g y _ _ _ _ _ _ _ _ _ _
    have h : fixAvg B (fun ν => ((List.ofFn fun l => siteShift ν (g l)).prod * y).trace.re) = y.trace.re :=
      (fixAvg_congr fun ν _ => by rw [List.ofFn_zero, List.prod_nil, Matrix.one_mul]).trans (fixAvg_const B y.trace.re)
    rw [h, pow_zero, one_mul, sub_self, mul_zero, add_zero]
  | succ m ih =>
    intro B W g y hg hg1 hW hb hB hdisj htr hn hy hyc
    obtain ⟨P, hP⟩ : ∃ P : Equiv.Perm (Fin n) → SecOp n q p p' Unit,
        ∀ τ, P τ = (List.ofFn fun l : Fin m => siteShift τ (g l.succ)).prod := ⟨_, fun _ => rfl⟩
    have hsplit : ∀ ν : Equiv.Perm (Fin n),
        (List.ofFn fun l => siteShift ν (g l)).prod = siteShift ν (g 0) * P ν := by
      intro ν
      rw [List.ofFn_succ, List.prod_cons, hP]
    have hPa : ∀ τ : Equiv.Perm (Fin n), (∀ i ∈ B ∪ W 0, τ i = i) → ActsOn p p' Unit (W 0)ᶜ (P τ) := by
      intro τ hτ
      rw [hP]
      refine actsOn_list_prod hq _ fun X hX => ?_
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
      refine actsOn_mono hq (fun v hv => ?_) (actsOn_siteShift (hW l.succ) τ)
      obtain ⟨u, hu, huv⟩ := Finset.mem_map.1 hv
      have huv' : τ u = v := huv
      refine Finset.mem_compl.2 fun hv0 => ?_
      have h1 : τ v = v := hτ v (Finset.mem_union_right _ hv0)
      have h2 : u = v := τ.injective (huv'.trans h1.symm)
      rw [h2] at hu
      exact Finset.disjoint_left.1 (hdisj l.succ 0 (Fin.succ_ne_zero l)) hu hv0
    have hn' : b * (m + 1) = b * m + b := by ring
    rw [hn'] at hn
    have inner : ∀ ν : Equiv.Perm (Fin n), (∀ i ∈ B, ν i = i) →
        fixAvg (B ∪ W 0) (fun τ => ((List.ofFn fun l => siteShift (ν * τ) (g l)).prod * y).trace.re) ≤
          x ^ m * (siteShift ν (g 0) * y).trace.re + 2 * θ * (1 - x ^ m) := by
      intro ν _
      have htr1 : (g 0).trace.re ≤ 1 * D := by
        have h1 := re_tr_nonneg (hg1 0)
        rw [trace_sub, Complex.sub_re, h1D] at h1
        linarith only [h1]
      have hyc' : (c • (1 : SecOp n q p p' Unit) - siteShift ν⁻¹ y).PosSemidef := by
        rw [← siteShift_smul_one_sub]
        exact posSemidef_siteShift ν⁻¹ hyc
      obtain ⟨y', hy', hyc₁, htr', hmeas⟩ := exists_measured_le hq (hg 0) (hW 0) (posSemidef_siteShift ν⁻¹ hy) hc.le hyc'
        (by rw [← hD]; exact htr1)
      rw [one_mul] at hyc₁
      have h1 : fixAvg (B ∪ W 0) (fun τ => ((List.ofFn fun l => siteShift (ν * τ) (g l)).prod * y).trace.re) =
          fixAvg (B ∪ W 0) fun τ => ((List.ofFn fun l : Fin m => siteShift τ (g l.succ)).prod * y').trace.re := by
        refine fixAvg_congr fun τ hτ => congrArg Complex.re ?_
        have e1 : siteShift (ν * τ) (g 0) = siteShift ν (g 0) := by
          rw [← siteShift_comp, siteShift_of_fixed (hW 0) fun v hv => hτ v (Finset.mem_union_right _ hv)]
        have e2 : P (ν * τ) = siteShift ν (P τ) := by
          have e3 : (fun l : Fin m => siteShift (ν * τ) (g l.succ)) =
              siteShift ν ∘ fun l : Fin m => siteShift τ (g l.succ) := rfl
          rw [hP, hP, siteShift_list_prod, List.map_ofFn, e3]
        have e4 : Commute (g 0) (P τ) := ActsOn.commute_of_disjoint disjoint_compl_right (hW 0) (hPa τ hτ)
        rw [hsplit, e1, e2, ← siteShift_mul, trace_siteShift_mul_eq, e4.eq, ← hP,
          hmeas (W 0)ᶜ (P τ) disjoint_compl_right (hPa τ hτ)]
      have n1 : b * M + (B ∪ W 0).card + b * m ≤ n := by
        have d1 := Finset.card_union_le B (W 0)
        have d2 := hb 0
        omega
      have h2 := ih (B ∪ W 0) (fun l => W l.succ) (fun l => g l.succ) y' (fun l => hg l.succ) (fun l => hg1 l.succ)
        (fun l => hW l.succ) (fun l => hb l.succ)
        (fun l => Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_union.1 hv').elim
          (fun h => Finset.disjoint_left.1 (hB l.succ) hv h)
          fun h => Finset.disjoint_left.1 (hdisj l.succ 0 (Fin.succ_ne_zero l)) hv h)
        (fun l l' hl => hdisj l.succ l'.succ fun h => hl (Fin.succ_injective m h)) (fun l => htr l.succ) n1 hy' hyc₁
      rw [h1, trace_siteShift_mul_eq, ← htr']
      exact h2
    have hp0 : 0 ≤ y.trace.re := re_tr_nonneg hy
    have hxm : (0 : ℝ) ≤ x ^ m := pow_nonneg hx0.le m
    have h3 : fixAvg B (fun ν => (siteShift ν (g 0) * y).trace.re) ≤ x * y.trace.re + θ := by
      rcases le_total θ y.trace.re with h | h
      · have h4 := fixAvg_effect_le hq hκ hc hM (hb 0) (hB 0) (by omega : b * M + B.card ≤ n) (hg 0) (hg1 0) (hW 0)
          (by rw [← hD]; exact htr 0) hy hyc
        rw [← hD] at h4
        have hp : 0 < y.trace.re := hθ.trans_le h
        have h5 : Real.log (c * D / y.trace.re) / M ≤ x / 2 := by
          refine le_trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg M)) hθx
          exact div_le_div_of_nonneg_left (by positivity) hθ h
        have h6 : y.trace.re * (Real.exp 1 * κ + Real.log (c * D / y.trace.re) / M) ≤ y.trace.re * x :=
          mul_le_mul_of_nonneg_left (by linarith only [h5, hκx]) hp0
        linarith only [h4, h6, hθ]
      · have h4 : fixAvg B (fun ν => (siteShift ν (g 0) * y).trace.re) ≤ fixAvg B fun _ => y.trace.re := by
          refine fixAvg_mono fun ν _ => ?_
          have h5 := Rqc.re_trace_mul_nonneg (posSemidef_siteShift ν (hg1 0)) hy
          rw [siteShift_one_sub, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h5
          linarith only [h5]
        rw [fixAvg_const] at h4
        have h5 : 0 ≤ x * y.trace.re := mul_nonneg hx0.le hp0
        linarith only [h4, h5, h]
    rw [fixAvg_tower (Finset.subset_union_left : B ⊆ B ∪ W 0)]
    refine (fixAvg_mono inner).trans ?_
    have h7 : fixAvg B (fun ν => x ^ m * (siteShift ν (g 0) * y).trace.re + 2 * θ * (1 - x ^ m)) =
        x ^ m * fixAvg B (fun ν => (siteShift ν (g 0) * y).trace.re) + 2 * θ * (1 - x ^ m) := by
      have h8 := fixAvg_sum B fun (i : Fin 2) ν => if i = 0 then x ^ m * (siteShift ν (g 0) * y).trace.re else 2 * θ * (1 - x ^ m)
      simp only [Fin.sum_univ_two, ite_true, Fin.isValue, one_ne_zero, ite_false] at h8
      rw [h8, fixAvg_const_mul, fixAvg_const]
    rw [h7]
    have h9 := mul_le_mul_of_nonneg_left h3 hxm
    have h10 : θ * x ^ m * (2 * x) ≤ θ * x ^ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hx1]) (mul_nonneg hθ.le hxm)
    rw [pow_succ]
    linarith only [h9, h10]

end StrongKDesign.UnifAdd

end
