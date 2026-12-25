import RqcLean.Entropy.Pinching.Family
import Misc.RqcLean.Entropy.BlockCE

/-!
# Pinching by a family of commuting projections: blocks and bad patterns

Setting of `RqcLean/Entropy/Pinching/Family.lean`: `Q b` (`b : Fin M`) are commuting orthogonal projections
(`IsProjFamily Q`), `patProj Q s` is the projector of the pattern `s : Fin M → Bool` and `famPinch Q` the pinching by all
patterns.

## Main results

* `IsCondExp.map_patProj`: a conditional expectation that fixes every `Q b` fixes every pattern projector;
  `IsProjFamily.famPinch_comm`: `famPinch Q` commutes with every map that commutes with all `pinch (Q b)`;
  `IsProjFamily.Drel_sum_patProj`: the relative entropy is additive over the blocks `Π_s ρ Π_s`.
* **`IsProjFamily.Drel_famPinch_le_witness`**: let `F` be a conditional expectation that fixes every `Q b`, with
  `X ≤ r · F X` for `X ⪰ 0`, and `σ = famPinch Q ρ`. If `D(Q_b σ Q_b ‖ F(Q_b σ Q_b)) ≤ W b` for all `b`, then

    `D(σ ‖ F σ) ≤ (2/M) Σ_b W b + log r · tr(badProj Q · ρ)`,

  where `badProj Q` is the sum of the pattern projectors with fewer than `M/2` factors `Q b`. Proof: `D(σ‖Fσ)` is
  the sum over the patterns `s` of `D_s = D(Π_s ρ Π_s ‖ F(Π_s ρ Π_s)) ≥ 0`; the hypothesis for `b` bounds the sum of
  the `D_s` with `s b = true`, so `Σ_s patCount s · D_s ≤ Σ_b W b`; a pattern that is not bad has
  `patCount s ≥ M/2`, and a bad one has `D_s ≤ tr(Π_s ρ) log r`.
* `IsProjFamily.re_trace_badProj_mul_le`: `tr(badProj Q · σ) ≤ Σ_T tr(cylProj Q T · σ)`, the sum over the sets `T`
  of `⌊M/2⌋ + 1` blocks; `IsProjFamily.re_trace_badProj_mul_le_trace`, `IsProjFamily.re_trace_badProj_mul_nonneg`:
  `0 ≤ tr(badProj Q · σ) ≤ tr σ` for `σ ⪰ 0`.
-/

open Matrix

open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-! ## Products of commuting matrices -/

omit [DecidableEq ι] in
/-- `P (P X P) = P X P` for an idempotent `P`. -/
theorem proj_mul_block {P : Mat} (hPP : P * P = P) (X : Mat) : P * (P * X * P) = P * X * P := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]

omit [DecidableEq ι] in
/-- `(P X P) P = P X P` for an idempotent `P`. -/
theorem block_mul_proj {P : Mat} (hPP : P * P = P) (X : Mat) : P * X * P * P = P * X * P := by
  rw [Matrix.mul_assoc, hPP]

/-! ## The two blocks of one projection -/

/-- A conditional expectation that fixes `P` fixes both blocks of `P`. -/
theorem IsCondExp.map_projSel {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {P : Mat} (hFP : F P = P) (t : Bool) :
    F (projSel P t) = projSel P t := by
  cases t
  · rw [projSel_false, map_sub, hF.map_one, hFP]
  · exact hFP

/-! ## Patterns -/

/-- The number of blocks `b` with `s b = true`. -/
def patCount {M : ℕ} (s : Fin M → Bool) : ℕ := (Finset.univ.filter fun b => s b = true).card

/-- Double counting: `Σ_s patCount s · f s = Σ_b Σ_{s : s b = true} f s`. -/
theorem sum_patCount_mul {M : ℕ} (f : (Fin M → Bool) → ℝ) :
    ∑ s, (patCount s : ℝ) * f s =
      ∑ b, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s b = true), f s := by
  have h1 : ∀ s : Fin M → Bool, (patCount s : ℝ) * f s = ∑ b : Fin M, if s b = true then f s else 0 :=
    fun s => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, patCount]
  have h2 : ∀ b : Fin M, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s b = true), f s =
      ∑ s : Fin M → Bool, if s b = true then f s else 0 := fun b => Finset.sum_filter _ _
  calc ∑ s, (patCount s : ℝ) * f s = ∑ s : Fin M → Bool, ∑ b : Fin M, if s b = true then f s else 0 :=
        Finset.sum_congr rfl fun s _ => h1 s
    _ = ∑ b : Fin M, ∑ s : Fin M → Bool, if s b = true then f s else 0 := Finset.sum_comm
    _ = ∑ b, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s b = true), f s :=
        Finset.sum_congr rfl fun b _ => (h2 b).symm

/-- A pattern with fewer than `M/2` values `true` has a set of `⌊M/2⌋ + 1` blocks on which it is `false`. -/
theorem exists_powersetCard_of_bad {M : ℕ} {s : Fin M → Bool} (h : 2 * patCount s < M) :
    ∃ T ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)), ∀ b ∈ T, s b = false := by
  have hp : patCount s = (Finset.univ.filter fun b => s b = true).card := rfl
  have hc : M / 2 + 1 ≤ ((Finset.univ.filter fun b => s b = true)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hTc⟩, fun b hb => ?_⟩
  have h1 := hT hb
  rw [Finset.mem_compl, Finset.mem_filter] at h1
  exact Bool.eq_false_iff.2 fun h2 => h1 ⟨Finset.mem_univ b, h2⟩

/-- The counting inequality behind the witness bound: for `D ≥ 0` with `D s ≤ t s · L`,
`Σ_s D s ≤ (2/M) Σ_s patCount s · D s + L Σ_{s bad} t s`. -/
theorem sum_le_patCount_add_bad {M : ℕ} (hM : 0 < M) (D t : (Fin M → Bool) → ℝ) (hD : ∀ s, 0 ≤ D s) {L : ℝ}
    (hDt : ∀ s, D s ≤ t s * L) :
    ∑ s, D s ≤ 2 / (M : ℝ) * ∑ s, (patCount s : ℝ) * D s +
      L * ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => 2 * patCount s < M), t s := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have key : ∀ s : Fin M → Bool, D s ≤ 2 / (M : ℝ) * ((patCount s : ℝ) * D s) +
      if 2 * patCount s < M then L * t s else 0 := fun s => by
    have h0 : 0 ≤ 2 / (M : ℝ) * ((patCount s : ℝ) * D s) :=
      mul_nonneg (div_nonneg zero_le_two hMpos.le) (mul_nonneg (Nat.cast_nonneg _) (hD s))
    by_cases hbad : 2 * patCount s < M
    · rw [ite_eq_left hbad]
      calc D s ≤ t s * L := hDt s
        _ = 0 + L * t s := by ring
        _ ≤ 2 / (M : ℝ) * ((patCount s : ℝ) * D s) + L * t s := add_le_add h0 le_rfl
    · rw [ite_eq_right hbad, add_zero]
      have h2 : (M : ℝ) ≤ 2 * (patCount s : ℝ) := by exact_mod_cast not_lt.1 hbad
      calc D s = D s * 1 := (mul_one _).symm
        _ ≤ D s * (2 * (patCount s : ℝ) / M) :=
            mul_le_mul_of_nonneg_left ((one_le_div hMpos).2 h2) (hD s)
        _ = 2 / (M : ℝ) * ((patCount s : ℝ) * D s) := by ring
  calc ∑ s, D s ≤ ∑ s : Fin M → Bool, (2 / (M : ℝ) * ((patCount s : ℝ) * D s) +
        if 2 * patCount s < M then L * t s else 0) := Finset.sum_le_sum fun s _ => key s
    _ = 2 / (M : ℝ) * ∑ s, (patCount s : ℝ) * D s +
        L * ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => 2 * patCount s < M), t s := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]

/-! ## Families of commuting projections and their pattern projectors -/

/-- A conditional expectation that fixes every `Q b` fixes every pattern projector. -/
theorem IsCondExp.map_patProj {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) : ∀ {M : ℕ} {Q : Fin M → Mat},
    (∀ b, F (Q b) = Q b) → ∀ s : Fin M → Bool, F (patProj Q s) = patProj Q s := by
  intro M
  induction M with
  | zero =>
    intro Q _ s
    rw [patProj_zero]
    exact hF.map_one
  | succ M ih =>
    intro Q hFQ s
    have hA := ih (fun b => hFQ b.castSucc) fun i => s i.castSucc
    have hB := hF.map_projSel (hFQ (Fin.last M)) (s (Fin.last M))
    have h := hF.mul_left (patProj (fun i => Q i.castSucc) fun i => s i.castSucc)
      (projSel (Q (Fin.last M)) (s (Fin.last M)))
    rw [hA, hB] at h
    rw [patProj_succ Q s]
    exact h

/-- A block `Π_s X Π_s` of a Hermitian matrix is Hermitian. -/
theorem IsProjFamily.isHermitian_block {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (s : Fin M → Bool)
    {X : Mat} (hX : X.IsHermitian) : (patProj Q s * X * patProj Q s).IsHermitian := by
  show (patProj Q s * X * patProj Q s)ᴴ = patProj Q s * X * patProj Q s
  simp only [conjTranspose_mul, hQ.conjTranspose_patProj s, hX.eq, Matrix.mul_assoc]

/-! ## The pinching by a family -/

/-- The pinching by a family commutes with every linear map that commutes with the pinchings `pinch (Q b)`. -/
theorem IsProjFamily.famPinch_comm {E : Mat →ₗ[ℂ] Mat} : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    (∀ b X, pinch (Q b) (E X) = E (pinch (Q b) X)) → ∀ X, famPinch Q (E X) = E (famPinch Q X) := by
  intro M
  induction M with
  | zero =>
    intro Q _ _ X
    rw [famPinch_zero_apply, famPinch_zero_apply]
  | succ M ih =>
    intro Q hQ h X
    have h1 : famPinch (fun i => Q i.castSucc) (E (pinch (Q (Fin.last M)) X)) =
        E (famPinch (fun i => Q i.castSucc) (pinch (Q (Fin.last M)) X)) :=
      ih hQ.init (fun b Y => h b.castSucc Y) _
    rw [famPinch_succ hQ]
    simp only [LinearMap.comp_apply]
    rw [h (Fin.last M) X, h1]

/-- `Π_s · famPinch Q X · Π_s = Π_s X Π_s`. -/
theorem IsProjFamily.patProj_mul_famPinch_mul {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q)
    (s : Fin M → Bool) (X : Mat) : patProj Q s * famPinch Q X * patProj Q s = patProj Q s * X * patProj Q s := by
  rw [famPinch_apply, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single s]
  · rw [proj_mul_block (hQ.patProj_mul_self s), block_mul_proj (hQ.patProj_mul_self s)]
  · intro s' _ h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.patProj_mul_of_ne h.symm, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- `Q b · famPinch Q X · Q b` is the sum of the blocks `Π_s X Π_s` over the patterns with `s b = true`. -/
theorem IsProjFamily.mul_famPinch_mul {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (b : Fin M) (X : Mat) :
    Q b * famPinch Q X * Q b =
      ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s b = true), patProj Q s * X * patProj Q s := by
  rw [famPinch_apply, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := hQ.mul_patProj b s
  have h2 := hQ.patProj_mul b s
  by_cases hs : s b = true
  · rw [ite_eq_left hs] at h1 h2
    rw [ite_eq_left hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]
  · rw [ite_eq_right hs] at h1
    rw [ite_eq_right hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul]

/-! ## Relative entropy of the pinched state -/

/-- The relative entropy to a conditional expectation that fixes every `Q b` is additive over blocks `Π_s ρ Π_s`. -/
theorem IsProjFamily.Drel_sum_patProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {F : Mat →ₗ[ℂ] Mat}
    (hF : IsCondExp F) (hFQ : ∀ b, F (Q b) = Q b) {ρ : Mat} (hρ : ρ.IsHermitian) (S : Finset (Fin M → Bool)) :
    Drel (∑ s ∈ S, patProj Q s * ρ * patProj Q s) (F (∑ s ∈ S, patProj Q s * ρ * patProj Q s)) =
      ∑ s ∈ S, Drel (patProj Q s * ρ * patProj Q s) (F (patProj Q s * ρ * patProj Q s)) :=
  hF.Drel_sum_of_orthogonal S (patProj Q) (fun s => patProj Q s * ρ * patProj Q s)
    (fun s _ => hQ.patProj_mul_self s) (fun _ _ _ _ h => hQ.patProj_mul_of_ne h)
    (fun s _ => hF.map_patProj hFQ s) (fun s _ => hQ.isHermitian_block s hρ)
    (fun s _ => proj_mul_block (hQ.patProj_mul_self s) ρ) (fun s _ => block_mul_proj (hQ.patProj_mul_self s) ρ)

/-! ## The bad patterns -/

/-- The sum of the pattern projectors with fewer than half of the blocks carrying `Q b`. -/
def badProj {M : ℕ} (Q : Fin M → Mat) : Mat :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => 2 * patCount s < M), patProj Q s

theorem re_trace_badProj_mul {M : ℕ} (Q : Fin M → Mat) (σ : Mat) :
    (badProj Q * σ).trace.re =
      ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => 2 * patCount s < M), (patProj Q s * σ).trace.re := by
  rw [badProj, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem IsProjFamily.posSemidef_badProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) :
    (badProj Q).PosSemidef := by
  rw [badProj]
  exact Matrix.posSemidef_sum _ fun s _ => hQ.posSemidef_patProj s

theorem IsProjFamily.re_trace_badProj_mul_nonneg {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {σ : Mat}
    (hσ : σ.PosSemidef) : 0 ≤ (badProj Q * σ).trace.re :=
  re_trace_mul_nonneg hQ.posSemidef_badProj hσ

/-- `tr(badProj Q · σ) ≤ tr σ` for `σ ⪰ 0`. -/
theorem IsProjFamily.re_trace_badProj_mul_le_trace {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {σ : Mat}
    (hσ : σ.PosSemidef) : (badProj Q * σ).trace.re ≤ σ.trace.re := by
  have hall : ∑ s : Fin M → Bool, (patProj Q s * σ).trace.re = σ.trace.re := by
    calc ∑ s : Fin M → Bool, (patProj Q s * σ).trace.re = ((∑ s, patProj Q s) * σ).trace.re := by
          rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = σ.trace.re := by rw [sum_patProj, Matrix.one_mul]
  rw [re_trace_badProj_mul]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun s _ _ => re_trace_mul_nonneg (hQ.posSemidef_patProj s) hσ).trans hall.le

/-- **The per-leaf bound, abstract form.** Let `Q` be a family of `M ≥ 1` commuting projections, `F` a conditional
expectation that fixes every `Q b` with `X ≤ r · F X` for all `X ⪰ 0` (`r ≥ 1`), `ρ ≻ 0` and `σ = famPinch Q ρ`.
If `D(Q_b σ Q_b ‖ F(Q_b σ Q_b)) ≤ W b` for every `b`, then

  `D(σ ‖ F σ) ≤ (2/M) Σ_b W b + log r · tr(badProj Q · ρ)`. -/
theorem IsProjFamily.Drel_famPinch_le_witness {M : ℕ} (hM : 0 < M) {Q : Fin M → Mat} (hQ : IsProjFamily Q)
    {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hFQ : ∀ b, F (Q b) = Q b) {r : ℝ} (hr : 1 ≤ r)
    (hidx : ∀ X : Mat, X.PosSemidef → (r • F X - X).PosSemidef) {ρ : Mat} (hρ : ρ.PosDef) {W : Fin M → ℝ}
    (hW : ∀ b, Drel (Q b * famPinch Q ρ * Q b) (F (Q b * famPinch Q ρ * Q b)) ≤ W b) :
    Drel (famPinch Q ρ) (F (famPinch Q ρ)) ≤
      2 / (M : ℝ) * ∑ b, W b + Real.log r * (badProj Q * ρ).trace.re := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hPh := hQ.conjTranspose_patProj
  have hPP := hQ.patProj_mul_self
  have hFP := hF.map_patProj hFQ
  have h2 : ∀ b, ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => s b = true),
      Drel (patProj Q s * ρ * patProj Q s) (F (patProj Q s * ρ * patProj Q s)) ≤ W b := fun b => by
    rw [← hQ.Drel_sum_patProj hF hFQ hρ.isHermitian, ← hQ.mul_famPinch_mul b ρ]
    exact hW b
  have h3 : ∑ s, (patCount s : ℝ) *
      Drel (patProj Q s * ρ * patProj Q s) (F (patProj Q s * ρ * patProj Q s)) ≤ ∑ b, W b :=
    (sum_patCount_mul fun s =>
      Drel (patProj Q s * ρ * patProj Q s) (F (patProj Q s * ρ * patProj Q s))).trans_le
      (Finset.sum_le_sum fun b _ => h2 b)
  have h4 := sum_le_patCount_add_bad hM
    (fun s => Drel (patProj Q s * ρ * patProj Q s) (F (patProj Q s * ρ * patProj Q s)))
    (fun s => (patProj Q s * ρ).trace.re) (fun s => hF.Drel_block_nonneg (hPh s) (hPP s) (hFP s) hρ)
    (fun s => hF.Drel_block_le_log (hPh s) (hPP s) (hFP s) hρ hr hidx)
  rw [famPinch_apply, hQ.Drel_sum_patProj hF hFQ hρ.isHermitian, re_trace_badProj_mul]
  exact h4.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (div_nonneg zero_le_two hMpos.le)) le_rfl)

/-! ## Cylinder projectors -/

/-- **Union bound for the bad patterns**: `tr(badProj Q · σ) ≤ Σ_T tr(cylProj Q T · σ)`, the sum over the sets `T`
of `⌊M/2⌋ + 1` blocks, for `σ ⪰ 0`. -/
theorem IsProjFamily.re_trace_badProj_mul_le {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {σ : Mat}
    (hσ : σ.PosSemidef) :
    (badProj Q * σ).trace.re ≤
      ∑ T ∈ Finset.powersetCard (M / 2 + 1) Finset.univ, (cylProj Q T * σ).trace.re := by
  have hw : ∀ s : Fin M → Bool, 0 ≤ (patProj Q s * σ).trace.re := fun s =>
    re_trace_mul_nonneg (hQ.posSemidef_patProj s) hσ
  have hite : ∀ (s : Fin M → Bool) (T : Finset (Fin M)),
      0 ≤ if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0 := fun s T => by
    split_ifs
    exacts [hw s, le_rfl]
  have hcyl : ∀ T : Finset (Fin M), (cylProj Q T * σ).trace.re =
      ∑ s : Fin M → Bool, if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0 := fun T => by
    rw [cylProj, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_filter]
  calc (badProj Q * σ).trace.re
      = ∑ s : Fin M → Bool, if 2 * patCount s < M then (patProj Q s * σ).trace.re else 0 := by
        rw [re_trace_badProj_mul, Finset.sum_filter]
    _ ≤ ∑ s : Fin M → Bool, ∑ T ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)),
          if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hbad : 2 * patCount s < M
        · obtain ⟨T, hT, hTs⟩ := exists_powersetCard_of_bad hbad
          rw [ite_eq_left hbad]
          calc (patProj Q s * σ).trace.re
              = if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0 := (ite_eq_left hTs).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun T : Finset (Fin M) =>
                  if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0)
                (fun T _ => hite s T) hT
        · rw [ite_eq_right hbad]
          exact Finset.sum_nonneg fun T _ => hite s T
    _ = ∑ T ∈ Finset.powersetCard (M / 2 + 1) (Finset.univ : Finset (Fin M)), ∑ s : Fin M → Bool,
          if (∀ b ∈ T, s b = false) then (patProj Q s * σ).trace.re else 0 := Finset.sum_comm
    _ = ∑ T ∈ Finset.powersetCard (M / 2 + 1) Finset.univ, (cylProj Q T * σ).trace.re :=
        Finset.sum_congr rfl fun T _ => (hcyl T).symm

end Rqc

end
