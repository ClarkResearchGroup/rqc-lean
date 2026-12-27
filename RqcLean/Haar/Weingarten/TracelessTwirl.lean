import RqcLean.Haar.GroupTwirl
import RqcLean.Haar.TensorPower
import RqcLean.Haar.Weingarten.CasimirBound
import RqcLean.Haar.Weingarten.LieIndex

/-!
# Averages of traceless operators over tensor powers of unitaries

An operator `X` on `t` copies of `ℂ^ι` is traceless if every contraction of one row index with one column index vanishes
(`Rqc.Weingarten.IsTraceless`). Conjugation by `U^{⊗t}` preserves this property, and so does every average of such
conjugations. The average over Haar measure maps every traceless operator on `t ≥ 1` copies to `0`.

## Proof

* A contraction of `U^{⊗t} X (U^{⊗t})ᴴ` is `U^{⊗(t-1)} Y (U^{⊗(t-1)})ᴴ`, where `Y` is the same contraction of `X`.
* The Haar average `Y` of `X` commutes with every `U^{⊗t}`, hence with the infinitesimal action of every matrix, so the
  Casimir operator maps it to `0`. The eigenvalues of the Casimir operator on nonzero traceless operators are at least
  `t D`, with `D = card ι` (`casimir_ge_card_mul_of_isTraceless`), so `Y = 0`.

## Main results

* **`IsTraceless.conj_tpowι`**: `U^{⊗t} X (U^{⊗t})ᴴ` is traceless if `X` is;
* **`IsTraceless.groupTwirl_comp`**, `IsTraceless.groupTwirl`: averages of these conjugations are traceless if `X` is;
* `genAct_eq_zero_of_inRepCommutant`: the matrix units act as `0` on an operator that commutes with every `U^{⊗t}`;
* **`IsTraceless.groupTwirl_haar_eq_zero`**: the Haar average of a traceless operator on `t ≥ 1` copies is `0`.
-/

open Matrix MeasureTheory

noncomputable section

namespace Rqc.Weingarten

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-! ## Conjugation and averages preserve tracelessness -/

/-- **Conjugation by the tensor power of a unitary preserves tracelessness.** -/
theorem IsTraceless.conj_tpowι {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (U : UGι ι) :
    IsTraceless (tpowι t (U : Matrix ι ι ℂ) * X * (tpowι t (U : Matrix ι ι ℂ))ᴴ) := by
  intro r s I J
  obtain _ | t := t
  · exact r.elim0
  have hU : ∀ a b, ∑ c, (U : Matrix ι ι ℂ) c a * star ((U : Matrix ι ι ℂ) c b) = if b = a then 1 else 0 :=
    fun a b => by
      have h := congrFun (congrFun (conjTranspose_mul_self_of_mem_unitaryGroup U.2) b) a
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hcomm : ∀ F : ι → ι → (Fin t → ι) → ι → (Fin t → ι) → ℂ,
      ∑ c, ∑ a, ∑ K, ∑ b, ∑ L, F c a K b L = ∑ K, ∑ L, ∑ a, ∑ b, ∑ c, F c a K b L := fun F =>
    calc _ = ∑ a, ∑ K, ∑ b, ∑ L, ∑ c, F c a K b L := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ K, ∑ a, ∑ L, ∑ b, ∑ c, F c a K b L := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun K _ => Finset.sum_comm
  rw [← Fin.insertNth_self_removeNth r I, ← Fin.insertNth_self_removeNth s J]
  generalize I r = i₀, r.removeNth I = I', J s = j₀, s.removeNth J = J'
  simp only [Fin.update_insertNth]
  calc _ = ∑ c, ∑ a, ∑ K, ∑ b, ∑ L, (U : Matrix ι ι ℂ) c a * star ((U : Matrix ι ι ℂ) c b) *
        (tpowι t (U : Matrix ι ι ℂ) I' K *
          X (Fin.insertNth (α := fun _ => ι) r a K) (Fin.insertNth (α := fun _ => ι) s b L) *
          star (tpowι t (U : Matrix ι ι ℂ) J' L)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [conj_tpowι_apply, sum_insertNth r]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun K _ => ?_
        rw [sum_insertNth s]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun L _ => ?_
        rw [tpowι_insertNth, tpowι_insertNth, star_mul']
        ring
    _ = ∑ K, ∑ L, ∑ a, ∑ b, (∑ c, (U : Matrix ι ι ℂ) c a * star ((U : Matrix ι ι ℂ) c b)) *
        (tpowι t (U : Matrix ι ι ℂ) I' K *
          X (Fin.insertNth (α := fun _ => ι) r a K) (Fin.insertNth (α := fun _ => ι) s b L) *
          star (tpowι t (U : Matrix ι ι ℂ) J' L)) := by
        simp only [Finset.sum_mul]
        exact hcomm _
    _ = 0 := by
        refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun L _ => ?_
        have h := hX r s (Fin.insertNth (α := fun _ => ι) r i₀ K) (Fin.insertNth (α := fun _ => ι) s j₀ L)
        simp only [Fin.update_insertNth] at h
        simp only [hU, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.sum_mul, ← Finset.mul_sum, h, mul_zero, zero_mul]

section Averages

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- **Averages over tensor powers preserve tracelessness**: if `X` is traceless, then so is the average of
`φ(g)^{⊗t} X (φ(g)^{⊗t})ᴴ`, for a continuous homomorphism `φ` into the unitary group. -/
theorem IsTraceless.groupTwirl_comp {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (φ : G →ₜ* UGι ι) :
    IsTraceless (Rqc.groupTwirl μ ((tpowRepι t ι).comp φ) X) := by
  intro r s I J
  simp only [groupTwirl_apply, mint, Matrix.of_apply]
  rw [← integral_finsetSum _ fun c _ =>
    integrable_of_cont ((continuous_conj_rep ((tpowRepι t ι).comp φ) X).matrix_elem _ _)]
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun g => hX.conj_tpowι (φ g) r s I J)

end Averages

/-- The average of `U^{⊗t} X (U^{⊗t})ᴴ` over a probability measure on the unitary group is traceless if `X` is. -/
theorem IsTraceless.groupTwirl {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (ν : Measure (UGι ι))
    [IsProbabilityMeasure ν] : IsTraceless (Rqc.groupTwirl ν (tpowRepι t ι) X) :=
  hX.groupTwirl_comp ν (ContinuousMonoidHom.id (UGι ι))

/-! ## The Haar average -/

/-- The matrix units act as `0` on an operator that commutes with `U^{⊗t}` for every unitary `U`. -/
theorem genAct_eq_zero_of_inRepCommutant {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (hY : InRepCommutant (tpowRepι t ι) Y) (a b : ι) : genAct a b Y = 0 := by
  rw [genAct_eq_commutator, sub_eq_zero]
  exact lieActι_comm_of_unitary (AlgHom.id ℂ (Matrix ι ι ℂ)) (fun U => hY U) (Matrix.single a b 1)

/-- **The Haar average of a traceless operator on `t ≥ 1` copies is `0`.** -/
theorem IsTraceless.groupTwirl_haar_eq_zero {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X)
    (ht : 1 ≤ t) : Rqc.groupTwirl (haarι ι) (tpowRepι t ι) X = 0 := by
  by_contra hne
  have h0 : Weingarten.casimir (Rqc.groupTwirl (haarι ι) (tpowRepι t ι) X) = 0 := by
    simp only [Weingarten.casimir,
      genAct_eq_zero_of_inRepCommutant (inRepCommutant_groupTwirl (haarι ι) (tpowRepι t ι) X)]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => map_zero (genActL a b)
  have h1 := casimir_ge_card_mul_of_isTraceless hne (hX.groupTwirl (haarι ι)) (L := 0)
    (by rw [h0, Complex.ofReal_zero, zero_smul])
  have hι : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    have : IsEmpty (Fin t → ι) := ⟨fun f => he.false (f ⟨0, ht⟩)⟩
    exact hne (Matrix.ext fun i => (this.false i).elim)
  have h2 : (0 : ℝ) < t * Fintype.card ι :=
    mul_pos (by exact_mod_cast ht) (by exact_mod_cast Fintype.card_pos)
  exact absurd h1 (not_le.2 h2)

end Rqc.Weingarten

end
