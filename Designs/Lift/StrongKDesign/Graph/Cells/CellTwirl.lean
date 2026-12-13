import StrongKDesign.Witness.K1
import StrongKDesign.Witness.IndepPath
import StrongKDesign.Middle.Lemma52Bridge
import StrongKDesign.Middle.MixedLemmas
import RqcLean.Haar.Twirl1

/-!
# The independent twirl of a cell: composition, single-copy twirl and prior bounds

For the single-log strong `k`-design theorem on expander graphs. On the register `PReg n q p p' × α` of the sector
`(p, p')`, `F_B = latIndepCE B = F⁻_B ∘ F⁺_B` is the independent twirl of the sites `B` (independent Haar unitaries
on the forward and on the conjugate copies of `B`, `Middle/IndepGlue.lean`), `Q_B = latQ B` the projector onto
"no pair on `B`", `z_B = 1 − Q_B = localPairProj B` and `Ω^{ij}_B = latPair α B i j` the pair projector of the
forward copy `i` and the conjugate copy `j` on `B`. Write `D_B = q^{|B|}` and `P_r = (r + 1)(r' + 1)`.

**Single-copy twirl (M3).** `F_B(Ω^{ij}_B) = D_B^{−2} · 1`. Through the region relabelling `regionMixedEquiv B`
the pair projector is `D_B⁻¹ · (pairOp ⊗ 1)` (`latPair_eq_locOp`) and `F_B` is the independent twirl `indepCE`
of `(Idx D_B p × Idx D_B p') × β` (`indepBridge_regionMixedEquiv`), which maps `pairOp ⊗ 1` to `D_B⁻¹ · 1`
(`indepCE_pairOp_kron_one`, the one-design on the forward copy `i`).

## Main results

* `latFwdCE_comm_of_disjoint`, `latConjCE_comm_of_disjoint`, **`latIndepCE_comm_of_disjoint`**: twirls of
  disjoint regions commute;
* `latFwdCE_latFwdCE_of_superset`, `latConjCE_latConjCE_of_superset`: `F^±_B ∘ F^±_L = F^±_L` for `B ⊆ L`;
* **`latIndepCE_comp_of_subset`** (`F_L ∘ F_B = F_L`) and **`latIndepCE_latIndepCE_of_subset`**
  (`F_B ∘ F_L = F_L`) for `B ⊆ L`;
* `latQ_mul_latIndepCE`, **`latIndepCE_latQ_mul_comm`**: `Q_B` commutes with the range of `F_B`, hence with the
  range of `F_L` for `B ⊆ L`;
* **`latIndepCE_latPair`** (M3): `F_B(Ω^{ij}_B) = D_B^{−2} · 1`; `latIndepCE_sum_latPair`;
* `latPair_le_localPairProj`: `Ω^{ij}_B ≤ z_B`;
* **`latIndepCE_localPairProj_ge`**, **`latIndepCE_localPairProj_le`** (M3(a)):
  `D_B^{−2} ≤ F_B(z_B) ≤ 2 P_r / D_B²` (the upper bound for `2(r + r' + 2) ≤ D_B`);
* `latIndepCE_localPairProj_mul_eq`, `commute_latIndepCE_localPairProj`: for `X` fixed by `F_B`,
  `F_L(z_B X) = F_L(F_B(z_B) X)` (`B ⊆ L`) and `F_B(z_B)` commutes with `X`;
* **`latIndepCE_localPairProj_mul_ge`**, **`latIndepCE_localPairProj_mul_le`** (M3(c)): for `B ⊆ L` and `X ⪰ 0`
  fixed by `F_B`, `D_B^{−2} F_L(X) ≤ F_L(z_B X) ≤ (2 P_r / D_B²) F_L(X)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Composition of the twirls of nested and of disjoint regions -/

section Composition

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem latIndepCE_apply (B : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α B X = latConjCE p p' α B (latFwdCE p p' α B X) := rfl

/-- Forward twirls of disjoint regions commute. -/
theorem latFwdCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α A (latFwdCE p p' α B X) = latFwdCE p p' α B (latFwdCE p p' α A X) := by
  rw [latFwdCE_eq_groupTwirl, latFwdCE_eq_groupTwirl]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_latFwdRep p p' α A u).commute_of_disjoint hd (actsOn_latFwdRep p p' α B v)).eq) X

/-- Conjugate twirls of disjoint regions commute. -/
theorem latConjCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α A (latConjCE p p' α B X) = latConjCE p p' α B (latConjCE p p' α A X) := by
  rw [latConjCE_eq_groupTwirl, latConjCE_eq_groupTwirl]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_latConjRep p p' α A u).commute_of_disjoint hd (actsOn_latConjRep p p' α B v)).eq) X

/-- **Independent twirls of disjoint regions commute.** -/
theorem latIndepCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α A (latIndepCE p p' α B X) = latIndepCE p p' α B (latIndepCE p p' α A X) := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α A B, latFwdCE_comm_of_disjoint p p' α hd,
    latConjCE_comm_of_disjoint p p' α hd, latFwdCE_latConjCE_comm p p' α B A]

/-- For `B ⊆ L`, `F⁺_B (F⁺_L X) = F⁺_L X`. -/
theorem latFwdCE_latFwdCE_of_superset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α B (latFwdCE p p' α L X) = latFwdCE p p' α L X := by
  simp only [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  rw [regionCE_regionCE_of_subset p 0 _ hq h]

/-- For `B ⊆ L`, `F⁻_B (F⁻_L X) = F⁻_L X`. -/
theorem latConjCE_latConjCE_of_superset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α B (latConjCE p p' α L X) = latConjCE p p' α L X := by
  simp only [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  rw [regionCE_regionCE_of_subset 0 p' _ hq h]

/-- **Absorption**: for `B ⊆ L`, `F_L (F_B X) = F_L X`. -/
theorem latIndepCE_comp_of_subset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α L (latIndepCE p p' α B X) = latIndepCE p p' α L X := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α L B, latFwdCE_latFwdCE_of_subset p p' α hq h,
    latConjCE_latConjCE_of_subset p p' α hq h]

/-- **`Fix F_L ⊆ Fix F_B`**: for `B ⊆ L`, `F_B (F_L X) = F_L X`. -/
theorem latIndepCE_latIndepCE_of_subset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α B (latIndepCE p p' α L X) = latIndepCE p p' α L X := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α B L, latFwdCE_latFwdCE_of_superset p p' α hq h,
    latConjCE_latConjCE_of_superset p p' α hq h]

/-- `Q_B` commutes with the range of `F_B`. -/
theorem latQ_mul_latIndepCE (B : Finset (Fin n)) (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latQ p p' α B * latIndepCE p p' α B Y = latIndepCE p p' α B Y * latQ p p' α B := by
  have hb : regionIndepCE (regionMixedEquiv (q := q) B p p' α) = latIndepCE p p' α B :=
    indepBridge_regionMixedEquiv B p p' α
  show regionPairKerProj (regionMixedEquiv (q := q) B p p' α) * latIndepCE p p' α B Y =
    latIndepCE p p' α B Y * regionPairKerProj (regionMixedEquiv (q := q) B p p' α)
  rw [← hb, regionIndepCE, pullMap_apply, regionPairKerProj, submatrix_mul_submatrix_equiv,
    submatrix_mul_submatrix_equiv, (commute_pairKerProjA_of_mixedCE (mixedCE_indepCE _)).eq]

/-- **`Q_B` commutes with `Fix F_L`** for `B ⊆ L`. -/
theorem latIndepCE_latQ_mul_comm (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latQ p p' α B * latIndepCE p p' α L X = latIndepCE p p' α L X * latQ p p' α B := by
  have := latQ_mul_latIndepCE p p' α B (latIndepCE p p' α L X)
  rwa [latIndepCE_latIndepCE_of_subset p p' α hq h X] at this

/-- For `X` fixed by `F_B`, `F_B(z_B) X = F_B(z_B X)`. -/
theorem latIndepCE_localPairProj_mul_fix {B : Finset (Fin n)}
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hXB : latIndepCE p p' α B X = X) :
    latIndepCE p p' α B (localPairProj B p p' α * X) = latIndepCE p p' α B (localPairProj B p p' α) * X := by
  have hF := isCondExp_latIndepCE (q := q) p p' α B
  calc latIndepCE p p' α B (localPairProj B p p' α * X)
      = latIndepCE p p' α B (localPairProj B p p' α * latIndepCE p p' α B X) := by rw [hXB]
    _ = latIndepCE p p' α B (localPairProj B p p' α) * latIndepCE p p' α B X := hF.mul_right _ _
    _ = latIndepCE p p' α B (localPairProj B p p' α) * X := by rw [hXB]

/-- For `B ⊆ L` and `X` fixed by `F_B`, `F_L(z_B X) = F_L(F_B(z_B) X)`. -/
theorem latIndepCE_localPairProj_mul_eq (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hXB : latIndepCE p p' α B X = X) :
    latIndepCE p p' α L (localPairProj B p p' α * X) =
      latIndepCE p p' α L (latIndepCE p p' α B (localPairProj B p p' α) * X) := by
  rw [← latIndepCE_comp_of_subset p p' α hq h (localPairProj B p p' α * X),
    latIndepCE_localPairProj_mul_fix p p' α hXB]

/-- For `X` fixed by `F_B`, `F_B(z_B)` commutes with `X` (`F_B(z_B)` is central in `Fix F_B`). -/
theorem commute_latIndepCE_localPairProj {B : Finset (Fin n)}
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hXB : latIndepCE p p' α B X = X) :
    Commute (latIndepCE p p' α B (localPairProj B p p' α)) X := by
  have hF := isCondExp_latIndepCE (q := q) p p' α B
  have hQ : localPairProj B p p' α * X = X * localPairProj B p p' α := by
    have h1 := latQ_mul_latIndepCE p p' α B X
    rw [hXB] at h1
    show (1 - latQ p p' α B) * X = X * (1 - latQ p p' α B)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1]
  show latIndepCE p p' α B (localPairProj B p p' α) * X = X * latIndepCE p p' α B (localPairProj B p p' α)
  calc latIndepCE p p' α B (localPairProj B p p' α) * X
      = latIndepCE p p' α B (localPairProj B p p' α * X) := (latIndepCE_localPairProj_mul_fix p p' α hXB).symm
    _ = latIndepCE p p' α B (latIndepCE p p' α B X * localPairProj B p p' α) := by rw [hQ, hXB]
    _ = latIndepCE p p' α B X * latIndepCE p p' α B (localPairProj B p p' α) := hF.mul_left _ _
    _ = X * latIndepCE p p' α B (localPairProj B p p' α) := by rw [hXB]

end Composition

/-! ## The single-copy twirl and the prior bounds -/

section SingleCopy

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Single-copy twirl (M3).** `F_B(Ω^{ij}_B) = q^{−2|B|} · 1`. -/
theorem latIndepCE_latPair (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latIndepCE (q := q) (r + 1) (r' + 1) α B (latPair α B i j) = (((q : ℂ) ^ B.card) ^ 2)⁻¹ • 1 := by
  have hb : regionIndepCE (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) =
      latIndepCE (r + 1) (r' + 1) α B :=
    indepBridge_regionMixedEquiv B (r + 1) (r' + 1) α
  have hh : 0 < q ^ B.card := pow_pos (by omega) _
  have hsub : ∀ c : ℂ, (c • (1 : Matrix (MReg (q ^ B.card) (r + 1) (r' + 1) (RegionSpec q B (r + 1) (r' + 1) α))
      (MReg (q ^ B.card) (r + 1) (r' + 1) (RegionSpec q B (r + 1) (r' + 1) α)) ℂ)).submatrix
        (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) =
      c • (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) := by
    intro c
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [latPair_eq_locOp hq, map_smul, ← hb, regionIndepCE, pullMap_apply, locOp, submatrix_submatrix_symm,
    indepCE_pairOp_kron_one hh i j, hsub, smul_smul]
  congr 1
  push_cast
  ring

/-- `F_B(Σ_{ij} Ω^{ij}_B) = P_r q^{−2|B|} · 1`. -/
theorem latIndepCE_sum_latPair (hq : 1 ≤ q) (B : Finset (Fin n)) :
    latIndepCE (q := q) (r + 1) (r' + 1) α B (∑ i, ∑ j, latPair α B i j) =
      ((((r + 1) * (r' + 1) : ℕ) : ℂ) * (((q : ℂ) ^ B.card) ^ 2)⁻¹) • 1 := by
  rw [map_sum]
  simp_rw [map_sum, latIndepCE_latPair hq]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- `Ω^{ij}_B ≤ z_B`. -/
theorem latPair_le_localPairProj (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (localPairProj (q := q) B (r + 1) (r' + 1) α - latPair α B i j).PosSemidef := by
  have hQΩ : latQ (q := q) (r + 1) (r' + 1) α B * latPair α B i j = 0 := latQ_mul_latPair hq B i j
  have hΩQ : latPair (q := q) α B i j * latQ (r + 1) (r' + 1) α B = 0 := by
    have h1 := congrArg conjTranspose hQΩ
    rwa [conjTranspose_mul, conjTranspose_latPair, conjTranspose_latQ, conjTranspose_zero] at h1
  have hzΩ : localPairProj (q := q) B (r + 1) (r' + 1) α * latPair α B i j = latPair α B i j := by
    show (1 - latQ (r + 1) (r' + 1) α B) * _ = _
    rw [Matrix.sub_mul, Matrix.one_mul, hQΩ, sub_zero]
  have hΩz : latPair (q := q) α B i j * localPairProj B (r + 1) (r' + 1) α = latPair α B i j := by
    show _ * (1 - latQ (r + 1) (r' + 1) α B) = _
    rw [Matrix.mul_sub, Matrix.mul_one, hΩQ, sub_zero]
  refine Rqc.posSemidef_of_proj ?_ ?_
  · rw [conjTranspose_sub, conjTranspose_localPairProj, conjTranspose_latPair]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, localPairProj_mul_self, hzΩ, hΩz,
      latPair_mul_self α hq]
    abel

/-- **Prior lower bound (M3(a)).** `F_B(z_B) ⪰ q^{−2|B|} · 1`. -/
theorem latIndepCE_localPairProj_ge (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (latIndepCE (q := q) (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α) -
      ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) • 1).PosSemidef := by
  have h1 := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B).posSemidef _
    (latPair_le_localPairProj (α := α) hq B 0 0)
  rw [map_sub, latIndepCE_latPair hq] at h1
  have hs : ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) = (((q : ℂ) ^ B.card) ^ 2)⁻¹ := by push_cast; ring
  rw [hs]
  exact h1

/-- **Prior upper bound (M3(a)).** For `2(r + r' + 2) ≤ q^{|B|}`, `F_B(z_B) ⪯ (2 P_r / q^{2|B|}) · 1`. -/
theorem latIndepCE_localPairProj_le (hq : 1 ≤ q) (B : Finset (Fin n))
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card) :
    ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℂ) • 1 -
      latIndepCE (q := q) (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α)).PosSemidef := by
  have ha : 1 / 2 ≤ pairAlpha (q ^ B.card) (r + 1) (r' + 1) := pairAlpha_ge_half hα
  have ha0 : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1) := by linarith
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha
      _ = 2 := by norm_num
  have hD := pairDominated_localPairProj (α := α) hq B ha0
  unfold PairDominated at hD
  have hF := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B).posSemidef _ hD
  rw [map_sub, map_smul, latIndepCE_sum_latPair hq B] at hF
  have hw : (0 : ℝ) ≤ (2 - (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹) * (((r + 1) * (r' + 1) : ℕ) : ℝ) /
      ((q : ℝ) ^ B.card) ^ 2 :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
  have hW : ((((2 - (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹) * (((r + 1) * (r' + 1) : ℕ) : ℝ) /
      ((q : ℝ) ^ B.card) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.2 hw)
  convert hF.add hW using 1
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- For `B ⊆ L` and `X` fixed by `F_B`: `F_L(z_B X) ⪰ q^{−2|B|} F_L(X)` (**conditional prior lower bound,
M3(c)**). -/
theorem latIndepCE_localPairProj_mul_ge (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hX : X.PosSemidef)
    (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    (latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X) -
      ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) • latIndepCE (r + 1) (r' + 1) α L X).PosSemidef := by
  have hY := latIndepCE_localPairProj_ge (α := α) (r := r) (r' := r') hq B
  have hc := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hXB
  have hYc : Commute (latIndepCE (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α) -
      ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) • 1) X := hc.sub_left ((Commute.one_left X).smul_left _)
  have hP := (isCondExp_latIndepCE (r + 1) (r' + 1) α L).posSemidef _ (posSemidef_mul_of_commute hY hX hYc)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
    ← latIndepCE_localPairProj_mul_eq (r + 1) (r' + 1) α hq h hXB] at hP
  exact hP

/-- For `B ⊆ L`, `2(r + r' + 2) ≤ q^{|B|}` and `X ⪰ 0` fixed by `F_B`:
`F_L(z_B X) ⪯ (2 P_r / q^{2|B|}) F_L(X)` (**conditional prior upper bound, M3(c)**). -/
theorem latIndepCE_localPairProj_mul_le (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hX : X.PosSemidef)
    (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℂ) •
        latIndepCE (r + 1) (r' + 1) α L X -
      latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X)).PosSemidef := by
  have hY := latIndepCE_localPairProj_le (α := α) (r := r) (r' := r') hq B hα
  have hc := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hXB
  have hYc : Commute ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℂ) •
      (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) -
      latIndepCE (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α)) X :=
    ((Commute.one_left X).smul_left _).sub_left hc
  have hP := (isCondExp_latIndepCE (r + 1) (r' + 1) α L).posSemidef _ (posSemidef_mul_of_commute hY hX hYc)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
    ← latIndepCE_localPairProj_mul_eq (r + 1) (r' + 1) α hq h hXB] at hP
  exact hP

end SingleCopy

end StrongKDesign

end
