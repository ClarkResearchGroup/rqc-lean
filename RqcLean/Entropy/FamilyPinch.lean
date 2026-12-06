import RqcLean.Entropy.BlockCE

/-!
# Pinching by a family of commuting projections

Let `Q b` (`b : Fin M`) be orthogonal projections that commute pairwise (`IsProjFamily Q`). A **pattern** is a
function `s : Fin M → Bool`; its projector `patProj Q s` is the product of the factors `Q b` (`s b = true`) and
`1 − Q b` (`s b = false`). The pattern projectors are pairwise orthogonal projections that sum to `1`, and

  `famPinch Q X = Σ_s patProj Q s · X · patProj Q s`

is the pinching by all of them: the composition of the commuting binary pinchings `pinch (Q b)`.

## Main results

* Atom algebra: `IsProjFamily.conjTranspose_patProj`, `IsProjFamily.patProj_mul_self`,
  `IsProjFamily.patProj_mul_of_ne`, `sum_patProj`, `IsProjFamily.mul_patProj`, `IsProjFamily.patProj_mul`,
  `commute_patProj`, `IsCondExp.map_patProj`.
* `famPinch_succ`: `famPinch Q = famPinch (Q ∘ castSucc) ∘ pinch (Q last)`;
  `IsProjFamily.isCondExp_famPinch`: `famPinch Q` is a conditional expectation;
  `IsProjFamily.famPinch_comm`: it commutes with every map that commutes with all `pinch (Q b)`.
* `IsProjFamily.Drel_famPinch_le_sum`: `D(ρ ‖ famPinch Q ρ) ≤ Σ_b D(ρ ‖ pinch (Q b) ρ)`.
* **`IsProjFamily.Drel_famPinch_le_witness`**: let `F` be a conditional expectation that fixes every `Q b`, with
  `X ≤ r · F X` for `X ⪰ 0`, and `σ = famPinch Q ρ`. If `D(Q_b σ Q_b ‖ F(Q_b σ Q_b)) ≤ W b` for all `b`, then

    `D(σ ‖ F σ) ≤ (2/M) Σ_b W b + log r · tr(badProj Q · ρ)`,

  where `badProj Q` is the sum of the pattern projectors with fewer than `M/2` factors `Q b`. Proof: `D(σ‖Fσ)` is
  the sum over the patterns `s` of `D_s = D(Π_s ρ Π_s ‖ F(Π_s ρ Π_s)) ≥ 0`; the hypothesis for `b` bounds the sum of
  the `D_s` with `s b = true`, so `Σ_s patCount s · D_s ≤ Σ_b W b`; a pattern that is not bad has
  `patCount s ≥ M/2`, and a bad one has `D_s ≤ tr(Π_s ρ) log r`.
* `cylProj Q T` (all blocks of `T` carry `1 − Q b`): `cylProj_empty`, `IsProjFamily.cylProj_insert`
  (`cylProj Q (insert c T) = (1 − Q c) · cylProj Q T`), `IsProjFamily.posSemidef_cylProj`.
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
/-- `(A B)(C D) = (A C)(B D)` when `B` and `C` commute. -/
theorem mul_mul_mul_of_commute {A B C D : Mat} (h : Commute B C) : A * B * (C * D) = A * C * (B * D) := by
  calc A * B * (C * D) = A * (B * C) * D := by simp only [Matrix.mul_assoc]
    _ = A * (C * B) * D := by rw [h.eq]
    _ = A * C * (B * D) := by simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- `(A B) X (A B) = A (B X B) A` when `A` and `B` commute. -/
theorem mul_mul_mul_mul_of_commute {A B : Mat} (h : Commute A B) (X : Mat) :
    A * B * X * (A * B) = A * (B * X * B) * A := by
  calc A * B * X * (A * B) = A * B * X * (B * A) := congrArg (fun Z => A * B * X * Z) h.eq
    _ = A * (B * X * B) * A := by simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- `P (P X P) = P X P` for an idempotent `P`. -/
theorem proj_mul_block {P : Mat} (hPP : P * P = P) (X : Mat) : P * (P * X * P) = P * X * P := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]

omit [DecidableEq ι] in
/-- `(P X P) P = P X P` for an idempotent `P`. -/
theorem block_mul_proj {P : Mat} (hPP : P * P = P) (X : Mat) : P * X * P * P = P * X * P := by
  rw [Matrix.mul_assoc, hPP]

/-! ## The two blocks of one projection -/

/-- The factor of a projection `P` in a pattern: `P` for `true`, `1 − P` for `false`. -/
def projSel (P : Mat) : Bool → Mat
  | true => P
  | false => 1 - P

omit [Fintype ι] in
theorem projSel_true (P : Mat) : projSel P true = P := rfl

omit [Fintype ι] in
theorem projSel_false (P : Mat) : projSel P false = 1 - P := rfl

omit [Fintype ι] in
theorem conjTranspose_projSel {P : Mat} (hP : Pᴴ = P) (t : Bool) : (projSel P t)ᴴ = projSel P t := by
  cases t
  · rw [projSel_false, conjTranspose_sub, conjTranspose_one, hP]
  · exact hP

theorem projSel_mul_self {P : Mat} (hPP : P * P = P) (t : Bool) : projSel P t * projSel P t = projSel P t := by
  cases t
  · exact compl_mul_compl hPP
  · exact hPP

theorem projSel_mul_of_ne {P : Mat} (hPP : P * P = P) {t t' : Bool} (h : t ≠ t') :
    projSel P t * projSel P t' = 0 := by
  cases t <;> cases t'
  · exact absurd rfl h
  · exact compl_mul_proj hPP
  · exact proj_mul_compl hPP
  · exact absurd rfl h

omit [Fintype ι] in
theorem projSel_true_add_false (P : Mat) : projSel P true + projSel P false = 1 := by
  rw [projSel_true, projSel_false]
  abel

/-- A matrix that commutes with `P` commutes with both blocks of `P` (left form). -/
theorem commute_projSel_left {P B : Mat} (h : Commute P B) (t : Bool) : Commute (projSel P t) B := by
  cases t
  · exact (Commute.one_left B).sub_left h
  · exact h

/-- A matrix that commutes with `P` commutes with both blocks of `P`. -/
theorem commute_projSel {A P : Mat} (h : Commute A P) (t : Bool) : Commute A (projSel P t) :=
  (commute_projSel_left h.symm t).symm

/-- A conditional expectation that fixes `P` fixes both blocks of `P`. -/
theorem IsCondExp.map_projSel {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {P : Mat} (hFP : F P = P) (t : Bool) :
    F (projSel P t) = projSel P t := by
  cases t
  · rw [projSel_false, map_sub, hF.map_one, hFP]
  · exact hFP

/-! ## Patterns -/

/-- Two functions on `Fin (M + 1)` that agree on `castSucc i` for all `i` and on `last M` are equal. -/
theorem funext_castSucc_last {M : ℕ} {β : Type*} {s s' : Fin (M + 1) → β}
    (h1 : (fun i : Fin M => s i.castSucc) = fun i => s' i.castSucc) (h2 : s (Fin.last M) = s' (Fin.last M)) :
    s = s' :=
  funext fun i => Fin.lastCases (motive := fun i => s i = s' i) h2 (fun j => congrFun h1 j) i

/-- The pattern on `M + 1` blocks with the values `s` on the first `M` blocks and `t` on the last block. -/
def patSnoc {M : ℕ} (s : Fin M → Bool) (t : Bool) : Fin (M + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) s t

theorem patSnoc_castSucc {M : ℕ} (s : Fin M → Bool) (t : Bool) (i : Fin M) : patSnoc s t i.castSucc = s i := by
  simp [patSnoc]

theorem patSnoc_last {M : ℕ} (s : Fin M → Bool) (t : Bool) : patSnoc s t (Fin.last M) = t := by
  simp [patSnoc]

/-- Patterns on `M + 1` blocks are the pairs (pattern on the first `M` blocks, value on the last block). -/
def patSnocEquiv (M : ℕ) : (Fin M → Bool) × Bool ≃ (Fin (M + 1) → Bool) where
  toFun p := patSnoc p.1 p.2
  invFun s := (fun i => s i.castSucc, s (Fin.last M))
  left_inv p := by
    rcases p with ⟨s, t⟩
    exact Prod.ext (funext fun i => patSnoc_castSucc s t i) (patSnoc_last s t)
  right_inv s := by
    refine funext_castSucc_last (funext fun i => ?_) ?_
    · exact patSnoc_castSucc _ _ i
    · exact patSnoc_last _ _

/-- A sum over the patterns on `M + 1` blocks, split by the value on the last block. -/
theorem sum_pat_succ {M : ℕ} {β : Type*} [AddCommMonoid β] (g : (Fin (M + 1) → Bool) → β) :
    ∑ s, g s = ∑ s : Fin M → Bool, (g (patSnoc s true) + g (patSnoc s false)) := by
  calc ∑ s, g s = ∑ p : (Fin M → Bool) × Bool, g (patSnocEquiv M p) := ((patSnocEquiv M).sum_comp g).symm
    _ = ∑ s : Fin M → Bool, ∑ t : Bool, g (patSnocEquiv M (s, t)) := Fintype.sum_prod_type _
    _ = ∑ s : Fin M → Bool, (g (patSnoc s true) + g (patSnoc s false)) :=
        Finset.sum_congr rfl fun s _ => (Fintype.sum_bool fun t => g (patSnocEquiv M (s, t))).trans rfl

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

/-- A family of pairwise commuting orthogonal projections. -/
structure IsProjFamily {M : ℕ} (Q : Fin M → Mat) : Prop where
  herm : ∀ b, (Q b)ᴴ = Q b
  idem : ∀ b, Q b * Q b = Q b
  comm : ∀ b c, Commute (Q b) (Q c)

omit [DecidableEq ι] in
/-- The first `M` members of a family of `M + 1` commuting projections. -/
theorem IsProjFamily.init {M : ℕ} {Q : Fin (M + 1) → Mat} (hQ : IsProjFamily Q) :
    IsProjFamily fun i => Q i.castSucc :=
  ⟨fun b => hQ.herm b.castSucc, fun b => hQ.idem b.castSucc, fun b c => hQ.comm b.castSucc c.castSucc⟩

/-- The projector of the pattern `s`: the product over the blocks `b` of `Q b` (`s b = true`) or `1 − Q b`
(`s b = false`). -/
def patProj : {M : ℕ} → (Fin M → Mat) → (Fin M → Bool) → Mat
  | 0, _, _ => 1
  | M + 1, Q, s =>
    patProj (fun i => Q i.castSucc) (fun i => s i.castSucc) * projSel (Q (Fin.last M)) (s (Fin.last M))

theorem patProj_zero (Q : Fin 0 → Mat) (s : Fin 0 → Bool) : patProj Q s = 1 := rfl

theorem patProj_succ {M : ℕ} (Q : Fin (M + 1) → Mat) (s : Fin (M + 1) → Bool) :
    patProj Q s = patProj (fun i => Q i.castSucc) (fun i => s i.castSucc) *
      projSel (Q (Fin.last M)) (s (Fin.last M)) := rfl

theorem patProj_patSnoc {M : ℕ} (Q : Fin (M + 1) → Mat) (s : Fin M → Bool) (t : Bool) :
    patProj Q (patSnoc s t) = patProj (fun i => Q i.castSucc) s * projSel (Q (Fin.last M)) t := by
  rw [patProj_succ Q (patSnoc s t)]
  simp only [patSnoc_castSucc, patSnoc_last]

/-- A matrix that commutes with every `Q b` commutes with every pattern projector. -/
theorem commute_patProj {A : Mat} : ∀ {M : ℕ} {Q : Fin M → Mat}, (∀ b, Commute A (Q b)) →
    ∀ s : Fin M → Bool, Commute A (patProj Q s) := by
  intro M
  induction M with
  | zero =>
    intro Q _ s
    rw [patProj_zero]
    exact Commute.one_right A
  | succ M ih =>
    intro Q hA s
    rw [patProj_succ Q s]
    exact (ih (fun b => hA b.castSucc) fun i => s i.castSucc).mul_right
      (commute_projSel (hA (Fin.last M)) (s (Fin.last M)))

/-- The last factor commutes with the pattern projectors of the first `M` blocks. -/
theorem IsProjFamily.commute_last {M : ℕ} {Q : Fin (M + 1) → Mat} (hQ : IsProjFamily Q) (t : Bool)
    (s : Fin M → Bool) : Commute (projSel (Q (Fin.last M)) t) (patProj (fun i => Q i.castSucc) s) :=
  commute_patProj (fun b => commute_projSel_left (hQ.comm (Fin.last M) b.castSucc) t) s

/-- The pattern projectors are Hermitian. -/
theorem IsProjFamily.conjTranspose_patProj : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    ∀ s : Fin M → Bool, (patProj Q s)ᴴ = patProj Q s := by
  intro M
  induction M with
  | zero =>
    intro Q _ s
    rw [patProj_zero, conjTranspose_one]
  | succ M ih =>
    intro Q hQ s
    rw [patProj_succ Q s, conjTranspose_mul, ih hQ.init, conjTranspose_projSel (hQ.herm (Fin.last M))]
    exact (hQ.commute_last (s (Fin.last M)) fun i => s i.castSucc).eq

/-- The pattern projectors are idempotent. -/
theorem IsProjFamily.patProj_mul_self : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    ∀ s : Fin M → Bool, patProj Q s * patProj Q s = patProj Q s := by
  intro M
  induction M with
  | zero =>
    intro Q _ s
    rw [patProj_zero, Matrix.one_mul]
  | succ M ih =>
    intro Q hQ s
    rw [patProj_succ Q s,
      mul_mul_mul_of_commute (hQ.commute_last (s (Fin.last M)) fun i => s i.castSucc), ih hQ.init,
      projSel_mul_self (hQ.idem (Fin.last M))]

/-- The projectors of two different patterns are orthogonal. -/
theorem IsProjFamily.patProj_mul_of_ne : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    ∀ {s s' : Fin M → Bool}, s ≠ s' → patProj Q s * patProj Q s' = 0 := by
  intro M
  induction M with
  | zero =>
    intro Q _ s s' h
    exact absurd (funext fun i => i.elim0) h
  | succ M ih =>
    intro Q hQ s s' h
    rw [patProj_succ Q s, patProj_succ Q s',
      mul_mul_mul_of_commute (hQ.commute_last (s (Fin.last M)) fun i => s' i.castSucc)]
    by_cases hl : s (Fin.last M) = s' (Fin.last M)
    · have hi : (fun i : Fin M => s i.castSucc) ≠ fun i => s' i.castSucc := fun hi =>
        h (funext_castSucc_last hi hl)
      rw [ih hQ.init hi, Matrix.zero_mul]
    · rw [projSel_mul_of_ne (hQ.idem (Fin.last M)) hl, Matrix.mul_zero]

/-- The pattern projectors sum to `1`. -/
theorem sum_patProj : ∀ {M : ℕ} (Q : Fin M → Mat), ∑ s, patProj Q s = 1 := by
  intro M
  induction M with
  | zero =>
    intro Q
    rw [Fintype.sum_unique, patProj_zero]
  | succ M ih =>
    intro Q
    have h : ∀ s : Fin M → Bool, patProj Q (patSnoc s true) + patProj Q (patSnoc s false) =
        patProj (fun i => Q i.castSucc) s := fun s => by
      rw [patProj_patSnoc, patProj_patSnoc, ← Matrix.mul_add, projSel_true_add_false, Matrix.mul_one]
    calc ∑ s, patProj Q s
        = ∑ s : Fin M → Bool, (patProj Q (patSnoc s true) + patProj Q (patSnoc s false)) :=
          sum_pat_succ (patProj Q)
      _ = ∑ s : Fin M → Bool, patProj (fun i => Q i.castSucc) s := Finset.sum_congr rfl fun s _ => h s
      _ = 1 := ih _

/-- The factor of block `b` in the pattern `s` is absorbed by the pattern projector. -/
theorem IsProjFamily.projSel_mul_patProj : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    ∀ (b : Fin M) (s : Fin M → Bool), projSel (Q b) (s b) * patProj Q s = patProj Q s := by
  intro M
  induction M with
  | zero =>
    intro Q _ b
    exact b.elim0
  | succ M ih =>
    intro Q hQ b s
    rw [patProj_succ Q s]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [← Matrix.mul_assoc, (hQ.commute_last (s (Fin.last M)) fun i => s i.castSucc).eq, Matrix.mul_assoc,
        projSel_mul_self (hQ.idem (Fin.last M))]
    · have h : projSel (Q j.castSucc) (s j.castSucc) *
          patProj (fun i => Q i.castSucc) (fun i => s i.castSucc) =
          patProj (fun i => Q i.castSucc) fun i => s i.castSucc := ih hQ.init j fun i => s i.castSucc
      rw [← Matrix.mul_assoc, h]

/-- `Q b · Π_s = Π_s` if `s b = true`, and `0` otherwise. -/
theorem IsProjFamily.mul_patProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) : Q b * patProj Q s = if s b then patProj Q s else 0 := by
  have h := hQ.projSel_mul_patProj b s
  by_cases hs : s b = true
  · rw [ite_eq_left hs]
    rw [hs, projSel_true] at h
    exact h
  · rw [ite_eq_right hs]
    rw [Bool.eq_false_iff.2 hs, projSel_false] at h
    rw [← h, ← Matrix.mul_assoc, proj_mul_compl (hQ.idem b), Matrix.zero_mul]

/-- `Π_s · Q b = Π_s` if `s b = true`, and `0` otherwise. -/
theorem IsProjFamily.patProj_mul {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) : patProj Q s * Q b = if s b then patProj Q s else 0 := by
  rw [← (commute_patProj (fun c => hQ.comm b c) s).eq]
  exact hQ.mul_patProj b s

/-- `(1 − Q b) · Π_s = Π_s` if `s b = false`, and `0` otherwise. -/
theorem IsProjFamily.compl_mul_patProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (b : Fin M)
    (s : Fin M → Bool) : (1 - Q b) * patProj Q s = if s b = false then patProj Q s else 0 := by
  have h := hQ.mul_patProj b s
  by_cases hs : s b = true
  · have hnf : ¬s b = false := fun hf => Bool.eq_false_iff.1 hf hs
    rw [ite_eq_left hs] at h
    rw [ite_eq_right hnf, Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  · rw [ite_eq_right hs] at h
    rw [ite_eq_left (Bool.eq_false_iff.2 hs), Matrix.sub_mul, Matrix.one_mul, h, sub_zero]

/-- The pattern projectors are positive semidefinite. -/
theorem IsProjFamily.posSemidef_patProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (s : Fin M → Bool) :
    (patProj Q s).PosSemidef :=
  posSemidef_of_proj (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s)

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

/-- The pinching by all patterns of the family: `X ↦ Σ_s Π_s X Π_s`. -/
def famPinch {M : ℕ} (Q : Fin M → Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := ∑ s, patProj Q s * X * patProj Q s
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

theorem famPinch_apply {M : ℕ} (Q : Fin M → Mat) (X : Mat) :
    famPinch Q X = ∑ s, patProj Q s * X * patProj Q s := rfl

/-- The pinching by the empty family is the identity. -/
theorem famPinch_zero_apply (Q : Fin 0 → Mat) (X : Mat) : famPinch Q X = X := by
  rw [famPinch_apply, Fintype.sum_unique, patProj_zero, Matrix.one_mul, Matrix.mul_one]

/-- `famPinch Q (B X C) = B (famPinch Q X) C` for `B`, `C` that commute with every `Q b`. -/
theorem famPinch_mul_mul_of_commute {M : ℕ} (Q : Fin M → Mat) {B C : Mat} (hB : ∀ b, Commute B (Q b))
    (hC : ∀ b, Commute C (Q b)) (X : Mat) : famPinch Q (B * X * C) = B * famPinch Q X * C := by
  rw [famPinch_apply, famPinch_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hb := (commute_patProj hB s).eq
  have hc := (commute_patProj hC s).eq
  calc patProj Q s * (B * X * C) * patProj Q s = patProj Q s * B * X * (C * patProj Q s) := by
        simp only [Matrix.mul_assoc]
    _ = B * patProj Q s * X * (patProj Q s * C) := by rw [hb, hc]
    _ = B * (patProj Q s * X * patProj Q s) * C := by simp only [Matrix.mul_assoc]

/-- The pinching by a family commutes with the pinching by a projection that commutes with the family. -/
theorem famPinch_pinch_of_commute {M : ℕ} (Q : Fin M → Mat) {P : Mat} (hP : ∀ b, Commute P (Q b)) (X : Mat) :
    famPinch Q (pinch P X) = pinch P (famPinch Q X) := by
  have hP' : ∀ b, Commute (1 - P) (Q b) := fun b => (Commute.one_left (Q b)).sub_left (hP b)
  rw [pinch_apply, pinch_apply, map_add, famPinch_mul_mul_of_commute Q hP hP,
    famPinch_mul_mul_of_commute Q hP' hP']

/-- The pinching by `M + 1` projections is the pinching by the last one followed by the pinching by the first
`M`. -/
theorem famPinch_succ {M : ℕ} {Q : Fin (M + 1) → Mat} (hQ : IsProjFamily Q) :
    famPinch Q = famPinch (fun i => Q i.castSucc) ∘ₗ pinch (Q (Fin.last M)) := by
  refine LinearMap.ext fun X => ?_
  have h : ∀ s : Fin M → Bool,
      patProj Q (patSnoc s true) * X * patProj Q (patSnoc s true) +
        patProj Q (patSnoc s false) * X * patProj Q (patSnoc s false) =
      patProj (fun i => Q i.castSucc) s * pinch (Q (Fin.last M)) X * patProj (fun i => Q i.castSucc) s :=
    fun s => by
      rw [patProj_patSnoc, patProj_patSnoc, mul_mul_mul_mul_of_commute (hQ.commute_last true s).symm,
        mul_mul_mul_mul_of_commute (hQ.commute_last false s).symm, projSel_true, projSel_false, pinch_apply,
        Matrix.mul_add, Matrix.add_mul]
  calc famPinch Q X = ∑ s, patProj Q s * X * patProj Q s := famPinch_apply Q X
    _ = ∑ s : Fin M → Bool, (patProj Q (patSnoc s true) * X * patProj Q (patSnoc s true) +
        patProj Q (patSnoc s false) * X * patProj Q (patSnoc s false)) :=
        sum_pat_succ fun s => patProj Q s * X * patProj Q s
    _ = ∑ s : Fin M → Bool,
        patProj (fun i => Q i.castSucc) s * pinch (Q (Fin.last M)) X * patProj (fun i => Q i.castSucc) s :=
        Finset.sum_congr rfl fun s _ => h s
    _ = (famPinch (fun i => Q i.castSucc) ∘ₗ pinch (Q (Fin.last M))) X := rfl

/-- **The pinching by a family of commuting projections is a conditional expectation.** -/
theorem IsProjFamily.isCondExp_famPinch : ∀ {M : ℕ} {Q : Fin M → Mat}, IsProjFamily Q →
    IsCondExp (famPinch Q) := by
  intro M
  induction M with
  | zero =>
    intro Q _
    have h : famPinch Q = LinearMap.id := LinearMap.ext fun X => famPinch_zero_apply Q X
    rw [h]
    exact isCondExp_linearMap_id
  | succ M ih =>
    intro Q hQ
    rw [famPinch_succ hQ]
    exact (ih hQ.init).comp_of_comm (isCondExp_pinch (hQ.herm (Fin.last M)) (hQ.idem (Fin.last M)))
      fun X => famPinch_pinch_of_commute (fun i => Q i.castSucc) (fun b => hQ.comm (Fin.last M) b.castSucc) X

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

/-- **Subadditivity of the pinching cost**: `D(ρ ‖ famPinch Q ρ) ≤ Σ_b D(ρ ‖ pinch (Q b) ρ)` for `ρ ≻ 0`. -/
theorem IsProjFamily.Drel_famPinch_le_sum {ρ : Mat} (hρ : ρ.PosDef) : ∀ {M : ℕ} {Q : Fin M → Mat},
    IsProjFamily Q → Drel ρ (famPinch Q ρ) ≤ ∑ b, Drel ρ (pinch (Q b) ρ) := by
  intro M
  induction M with
  | zero =>
    intro Q _
    calc Drel ρ (famPinch Q ρ) = 0 := by rw [famPinch_zero_apply, Drel_self]
      _ ≤ ∑ b, Drel ρ (pinch (Q b) ρ) := (Fin.sum_univ_zero _).ge
  | succ M ih =>
    intro Q hQ
    have hZ := isCondExp_pinch (hQ.herm (Fin.last M)) (hQ.idem (Fin.last M))
    have hP := hQ.init.isCondExp_famPinch
    have c := hP.Drel_chain' ρ (pinch (Q (Fin.last M)) ρ)
    have d := hP.Drel_le hρ (hZ.posDef hρ)
    have e : Drel ρ (famPinch (fun i => Q i.castSucc) ρ) ≤ ∑ b : Fin M, Drel ρ (pinch (Q b.castSucc) ρ) :=
      ih hQ.init
    rw [famPinch_succ hQ, LinearMap.comp_apply, Fin.sum_univ_castSucc]
    linarith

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

/-- The sum of the pattern projectors with `s b = false` on all blocks of `T`: the product of the `1 − Q b`,
`b ∈ T`. -/
def cylProj {M : ℕ} (Q : Fin M → Mat) (T : Finset (Fin M)) : Mat :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => ∀ b ∈ T, s b = false), patProj Q s

theorem cylProj_empty {M : ℕ} (Q : Fin M → Mat) : cylProj Q ∅ = 1 := by
  have h : (Finset.univ.filter fun s : Fin M → Bool => ∀ b ∈ (∅ : Finset (Fin M)), s b = false) =
      Finset.univ := Finset.filter_true_of_mem fun s _ b hb => by simp at hb
  rw [cylProj, h, sum_patProj]

theorem forall_mem_insert_false {M : ℕ} (s : Fin M → Bool) (c : Fin M) (T : Finset (Fin M)) :
    (∀ b ∈ insert c T, s b = false) ↔ s c = false ∧ ∀ b ∈ T, s b = false :=
  Finset.forall_mem_insert c T fun b => s b = false

/-- `cylProj Q (insert c T) = (1 − Q c) · cylProj Q T`. -/
theorem IsProjFamily.cylProj_insert {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (c : Fin M)
    (T : Finset (Fin M)) : cylProj Q (insert c T) = (1 - Q c) * cylProj Q T := by
  rw [cylProj, cylProj, Matrix.mul_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hQ.compl_mul_patProj c s]
  by_cases h1 : ∀ b ∈ T, s b = false
  · by_cases h2 : s c = false
    · rw [ite_eq_left ((forall_mem_insert_false s c T).2 ⟨h2, h1⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right fun h => h2 ((forall_mem_insert_false s c T).1 h).1, ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right fun h => h1 ((forall_mem_insert_false s c T).1 h).2, ite_eq_right h1]

theorem IsProjFamily.posSemidef_cylProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (T : Finset (Fin M)) :
    (cylProj Q T).PosSemidef := by
  rw [cylProj]
  exact Matrix.posSemidef_sum _ fun s _ => hQ.posSemidef_patProj s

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
