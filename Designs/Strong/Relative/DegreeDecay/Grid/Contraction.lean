import Designs.Strong.Relative.DegreeDecay.Proof
import RqcLean.Haar.Weingarten.CasimirRows

/-!
# From operators on `t` copies to traceless operators on fewer copies

The contraction `contr r s X` of the row copy `r` with the column copy `s` maps operators on `t + 1` copies to operators
on `t` copies. It commutes with conjugation by tensor powers, so with averages over gates, and with commutators, so with
the Casimir operator `regionCas`. If a joint eigenvector of such maps is not traceless, then one of its contractions is a
nonzero joint eigenvector on fewer copies with the same eigenvalues. By induction there is a nonzero traceless one.

`BrickworkDegreeDecay` concerns traceless operators. In this way it gives a bound for all operators on `t` copies of a
chain of `ℓ` sites: the product of the Casimir operator with three alternating layers is at most
`q^ℓ · 4 C² (1 + t)^(1 - 2 c)`.

## Main results

* `contr_conj`, `contr_groupTwirl_comp`, `contr_lieCommL`, `contr_regionCas`: the contraction commutes with these maps;
* **`exists_traceless_eigenvector`**: a joint eigenvector on `t` copies gives a traceless one on at most `t` copies;
* **`hsRe_regionCas_sandwich_le`**: `⟨X, Cas L L' L X⟩ ≤ q^ℓ · 4 C² (1 + t)^(1 - 2 c) ⟨X, X⟩` for the two layers `L`, `L'`
  of a chain of `ℓ` sites, in either order, if `t ≤ q^ℓ` and `2 c ≤ 1`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.GridDecay

open StrongDesign hiding Experiment
open Rqc hiding Reg UG embedGate
open Rqc.Weingarten
open PathGap (Op layerTwirlL)

section Contraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The contraction of the row copy `r` with the column copy `s`. -/
def contr (r s : Fin (t + 1)) :
    Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun X := Matrix.of fun I J =>
    ∑ c, X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s c J)
  map_add' X Y := by
    ext I J
    simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' a X := by
    ext I J
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

omit [DecidableEq ι] in
theorem contr_apply (r s : Fin (t + 1)) (X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) (I J : Fin t → ι) :
    contr r s X I J =
      ∑ c, X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s c J) := rfl

omit [DecidableEq ι] in
/-- An operator all of whose contractions vanish is traceless. -/
theorem isTraceless_of_contr {X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ} (h : ∀ r s, contr r s X = 0) :
    IsTraceless X := by
  intro r s I J
  have h1 := congrFun (congrFun (h r s) (r.removeNth I)) (s.removeNth J)
  rw [contr_apply, Matrix.zero_apply] at h1
  rw [← Fin.insertNth_self_removeNth r I, ← Fin.insertNth_self_removeNth s J]
  simp only [Fin.update_insertNth]
  exact h1

/-- **The contraction commutes with conjugation by tensor powers of a unitary.** -/
theorem contr_conj (r s : Fin (t + 1)) (U : UGι ι) (X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) :
    contr r s (tpowι (t + 1) (U : Matrix ι ι ℂ) * X * (tpowι (t + 1) (U : Matrix ι ι ℂ))ᴴ) =
      tpowι t (U : Matrix ι ι ℂ) * contr r s X * (tpowι t (U : Matrix ι ι ℂ))ᴴ := by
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
  ext I J
  rw [contr_apply, conj_tpowι_apply]
  calc _ = ∑ c, ∑ a, ∑ K, ∑ b, ∑ L, (U : Matrix ι ι ℂ) c a * star ((U : Matrix ι ι ℂ) c b) *
        (tpowι t (U : Matrix ι ι ℂ) I K *
          X (Fin.insertNth (α := fun _ => ι) r a K) (Fin.insertNth (α := fun _ => ι) s b L) *
          star (tpowι t (U : Matrix ι ι ℂ) J L)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [conj_tpowι_apply, sum_insertNth r]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun K _ => ?_
        rw [sum_insertNth s]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun L _ => ?_
        rw [tpowι_insertNth, tpowι_insertNth, star_mul']
        ring
    _ = ∑ K, ∑ L, ∑ a, ∑ b, (∑ c, (U : Matrix ι ι ℂ) c a * star ((U : Matrix ι ι ℂ) c b)) *
        (tpowι t (U : Matrix ι ι ℂ) I K *
          X (Fin.insertNth (α := fun _ => ι) r a K) (Fin.insertNth (α := fun _ => ι) s b L) *
          star (tpowι t (U : Matrix ι ι ℂ) J L)) := by
        simp only [Finset.sum_mul]
        exact hcomm _
    _ = _ := by
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
        simp only [hU, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.sum_mul, ← Finset.mul_sum, contr_apply]

/-- The contraction commutes with averages over tensor powers. -/
theorem contr_groupTwirl_comp {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G →ₜ* UGι ι) (r s : Fin (t + 1))
    (X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) :
    contr r s (groupTwirl μ ((tpowRepι (t + 1) ι).comp φ) X) =
      groupTwirl μ ((tpowRepι t ι).comp φ) (contr r s X) :=
  map_groupTwirl μ (π := (tpowRepι (t + 1) ι).comp φ) (σ := (tpowRepι t ι).comp φ) (contr r s)
    (fun g Y => contr_conj r s (φ g) Y) X

/-! ## Commutators -/

omit [Fintype ι] in
/-- The entries of `M` on copy `r`, with that copy split off. -/
theorem copyOp_insertNth_self (r : Fin (t + 1)) (M : Matrix ι ι ℂ) (c a : ι) (I K : Fin t → ι) :
    copyOp r M (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) r a K) =
      M c a * (1 : Matrix (Fin t → ι) (Fin t → ι) ℂ) I K := by
  have h : ∀ i, Function.update (fun _ : Fin (t + 1) => (1 : Matrix ι ι ℂ)) r M (r.succAbove i) = 1 := fun i =>
    Function.update_of_ne (Fin.succAbove_ne r i) _ _
  rw [copyOp_eq_kronPi, kronPi_apply, Fin.prod_univ_succAbove _ r, ← tpowι_one (ι := ι) t, tpowι_apply]
  simp only [Function.update_self, h, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype ι] in
/-- The entries of `M` on another copy than `r`, with copy `r` split off. -/
theorem copyOp_insertNth_succAbove (r : Fin (t + 1)) (m : Fin t) (M : Matrix ι ι ℂ) (c a : ι) (I K : Fin t → ι) :
    copyOp (r.succAbove m) M (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) r a K) =
      (1 : Matrix ι ι ℂ) c a * copyOp m M I K := by
  have h0 : Function.update (fun _ : Fin (t + 1) => (1 : Matrix ι ι ℂ)) (r.succAbove m) M r = 1 :=
    Function.update_of_ne (Fin.succAbove_ne r m).symm _ _
  have h : ∀ i, Function.update (fun _ : Fin (t + 1) => (1 : Matrix ι ι ℂ)) (r.succAbove m) M (r.succAbove i) =
      Function.update (fun _ : Fin t => (1 : Matrix ι ι ℂ)) m M i := fun i => by
    by_cases hi : i = m
    · subst hi
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne fun h' => hi (Fin.succAbove_right_injective h')]
  rw [copyOp_eq_kronPi, copyOp_eq_kronPi, kronPi_apply, kronPi_apply, Fin.prod_univ_succAbove _ r]
  simp only [h0, h, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype ι] in
/-- The entries of the infinitesimal action, with copy `r` split off. -/
theorem lieActι_insertNth (r : Fin (t + 1)) (M : Matrix ι ι ℂ) (c a : ι) (I K : Fin t → ι) :
    lieActι (t + 1) M (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) r a K) =
      M c a * (1 : Matrix (Fin t → ι) (Fin t → ι) ℂ) I K + (1 : Matrix ι ι ℂ) c a * lieActι t M I K := by
  rw [lieActι_eq_sum_copyOp, lieActι_eq_sum_copyOp, Matrix.sum_apply, Matrix.sum_apply, Fin.sum_univ_succAbove _ r,
    copyOp_insertNth_self, Finset.mul_sum]
  simp only [copyOp_insertNth_succAbove]

/-- **The contraction commutes with commutators.** -/
theorem contr_lieCommL (r s : Fin (t + 1)) (M : Matrix ι ι ℂ) (X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) :
    contr r s (lieCommL (t + 1) M X) = lieCommL t M (contr r s X) := by
  have h1 : ∀ (I J : Fin t → ι) (c : ι), (lieActι (t + 1) M * X) (Fin.insertNth (α := fun _ => ι) r c I)
      (Fin.insertNth (α := fun _ => ι) s c J) =
      ∑ a, M c a * X (Fin.insertNth (α := fun _ => ι) r a I) (Fin.insertNth (α := fun _ => ι) s c J) +
      ∑ K, lieActι t M I K * X (Fin.insertNth (α := fun _ => ι) r c K) (Fin.insertNth (α := fun _ => ι) s c J) := by
    intro I J c
    rw [Matrix.mul_apply, sum_insertNth r]
    simp only [lieActι_insertNth, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∀ (I J : Fin t → ι) (c : ι), (X * lieActι (t + 1) M) (Fin.insertNth (α := fun _ => ι) r c I)
      (Fin.insertNth (α := fun _ => ι) s c J) =
      ∑ a, M a c * X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s a J) +
      ∑ K, X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s c K) * lieActι t M K J := by
    intro I J c
    rw [Matrix.mul_apply, sum_insertNth s]
    simp only [lieActι_insertNth, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
  ext I J
  rw [contr_apply]
  simp only [lieCommL_apply, Matrix.sub_apply, h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h3 : ∑ c, ∑ a, M c a * X (Fin.insertNth (α := fun _ => ι) r a I) (Fin.insertNth (α := fun _ => ι) s c J) =
      ∑ c, ∑ a, M a c * X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s a J) :=
    Finset.sum_comm
  have h4 : ∑ c, ∑ K, lieActι t M I K *
      X (Fin.insertNth (α := fun _ => ι) r c K) (Fin.insertNth (α := fun _ => ι) s c J) =
      (lieActι t M * contr r s X) I J := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun K _ => by rw [contr_apply, Finset.mul_sum]
  have h5 : ∑ c, ∑ K, X (Fin.insertNth (α := fun _ => ι) r c I) (Fin.insertNth (α := fun _ => ι) s c K) *
      lieActι t M K J = (contr r s X * lieActι t M) I J := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun K _ => by rw [contr_apply, Finset.sum_mul]
  rw [h3, h4, h5]
  ring

/-- The contraction commutes with the Casimir operator of a region. -/
theorem contr_regionCas {κ σ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq σ] (e : ι ≃ κ × σ) (r s : Fin (t + 1))
    (X : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) : contr r s (regionCas e X) = regionCas e (contr r s X) := by
  simp only [regionCas_apply, map_sum, contr_lieCommL]

/-! ## Traceless eigenvectors -/

omit [DecidableEq ι] in
/-- **Traceless eigenvectors.** Let `S₁` and `S₂` be maps on operators on `t` copies, for every `t`, that commute with
contractions. A joint eigenvector on `t` copies gives a nonzero traceless one on at most `t` copies, with the same
eigenvalues. -/
theorem exists_traceless_eigenvector
    {S₁ S₂ : ∀ t : ℕ, Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (h₁ : ∀ (t : ℕ) (r s : Fin (t + 1)) X, contr r s (S₁ (t + 1) X) = S₁ t (contr r s X))
    (h₂ : ∀ (t : ℕ) (r s : Fin (t + 1)) X, contr r s (S₂ (t + 1) X) = S₂ t (contr r s X)) {x y : ℂ} :
    ∀ (t : ℕ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ), X ≠ 0 → S₁ t X = x • X → S₂ t X = y • X →
      ∃ w ≤ t, ∃ Y : Matrix (Fin w → ι) (Fin w → ι) ℂ, IsTraceless Y ∧ Y ≠ 0 ∧ S₁ w Y = x • Y ∧ S₂ w Y = y • Y := by
  intro t
  induction t with
  | zero => exact fun X hX hx hy => ⟨0, le_rfl, X, fun r => r.elim0, hX, hx, hy⟩
  | succ t ih =>
    intro X hX hx hy
    by_cases h : ∀ r s, contr r s X = 0
    · exact ⟨t + 1, le_rfl, X, isTraceless_of_contr h, hX, hx, hy⟩
    · push Not at h
      obtain ⟨r, s, hrs⟩ := h
      obtain ⟨w, hw, Y, hY⟩ := ih (contr r s X) hrs (by rw [← h₁, hx, map_smul]) (by rw [← h₂, hy, map_smul])
      exact ⟨w, hw.trans t.le_succ, Y, hY⟩

/-- The Casimir operator of the whole index type commutes with averages over tensor powers. -/
theorem regionCas_whole_groupTwirl_comp {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G →ₜ* UGι ι)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas (wholeRegion ι) (groupTwirl μ ((tpowRepι t ι).comp φ) X) =
      groupTwirl μ ((tpowRepι t ι).comp φ) (regionCas (wholeRegion ι) X) :=
  map_groupTwirl μ (π := (tpowRepι t ι).comp φ) (σ := (tpowRepι t ι).comp φ) (regionCas (wholeRegion ι))
    (fun g Y => regionCas_conj (wholeRegion ι) (φ g).2 (φ g).2
      (fun M => by rw [embFst_wholeRegion, embFst_wholeRegion]) Y) X

/-- A linear map that intertwines the members of two families intertwines their compositions along a list. -/
theorem map_listComp {κ m k : Type*} {E : κ → Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ}
    {F : κ → Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ} (T : Matrix m m ℂ →ₗ[ℂ] Matrix k k ℂ) {l : List κ}
    (h : ∀ i ∈ l, ∀ X, T (E i X) = F i (T X)) (X : Matrix m m ℂ) : T (listComp E l X) = listComp F l (T X) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listComp_cons, listComp_cons, h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem i hj)]

end Contraction

/-! ## Two layers of a chain -/

section Chain

variable {ℓ q t : ℕ}

/-- The layers `L`, `L'`, `L` of a chain, with `L` the layer of parity `m` and `L'` the other one. -/
def sandwichL (q ℓ m t : ℕ) : Op ℓ q t →ₗ[ℂ] Op ℓ q t :=
  layerTwirlL q t ℓ (m % 2) ∘ₗ layerTwirlL q t ℓ ((m + 1) % 2) ∘ₗ layerTwirlL q t ℓ (m % 2)

theorem sandwichL_apply (q ℓ m t : ℕ) (X : Op ℓ q t) : sandwichL q ℓ m t X =
    layerTwirlL q t ℓ (m % 2) (layerTwirlL q t ℓ ((m + 1) % 2) (layerTwirlL q t ℓ (m % 2) X)) := rfl

theorem contr_layerTwirlL (p : ℕ) (r s : Fin (t + 1)) (X : Op ℓ q (t + 1)) :
    contr r s (layerTwirlL q (t + 1) ℓ p X) = layerTwirlL q t ℓ p (contr r s X) :=
  map_listComp (contr r s) (fun i _ Y => contr_groupTwirl_comp (haarι (Fin q × Fin q)) (PathGap.gateRep i) r s Y) X

theorem regionCas_whole_layerTwirlL (p : ℕ) (X : Op ℓ q t) :
    regionCas (wholeRegion (Reg ℓ q)) (layerTwirlL q t ℓ p X) =
      layerTwirlL q t ℓ p (regionCas (wholeRegion (Reg ℓ q)) X) :=
  map_listComp (regionCas (wholeRegion (Reg ℓ q)))
    (fun i _ Y => regionCas_whole_groupTwirl_comp (haarι (Fin q × Fin q)) (PathGap.gateRep i) Y) X

/-- The bound `4 C² (1 + t)^(1 - 2 c)` of the product of the Casimir operator, divided by `q^ℓ`, with the two layers. -/
def casConst (C c : ℝ) (t : ℕ) : ℝ := 4 * C ^ 2 * (1 + (t : ℝ)) ^ (1 - 2 * c)

theorem casConst_nonneg (C c : ℝ) (t : ℕ) : 0 ≤ casConst C c t :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- `w (C (1 + w)^(-c))² ≤ C² (1 + t)^(1 - 2 c)` for `w ≤ t` and `2 c ≤ 1`. -/
theorem mul_sq_rpow_le {C c : ℝ} (hc : 2 * c ≤ 1) {w : ℕ} (hw : w ≤ t) :
    4 * (w : ℝ) * (C * (1 + (w : ℝ)) ^ (-c)) ^ 2 ≤ casConst C c t := by
  have h1 : (0 : ℝ) < 1 + w := by positivity
  have h2 : ((1 + (w : ℝ)) ^ (-c)) ^ 2 * (1 + w) = (1 + (w : ℝ)) ^ (1 - 2 * c) := by
    rw [sq, ← Real.rpow_add h1]
    nth_rewrite 2 [← Real.rpow_one (1 + (w : ℝ))]
    rw [← Real.rpow_add h1]
    congr 1
    ring
  have h3 : (1 + (w : ℝ)) ^ (1 - 2 * c) ≤ (1 + (t : ℝ)) ^ (1 - 2 * c) :=
    Real.rpow_le_rpow h1.le (by have : (w : ℝ) ≤ t := by exact_mod_cast hw
                                linarith only [this]) (by linarith only [hc])
  have h4 : ((1 + (w : ℝ)) ^ (-c)) ^ 2 * w ≤ (1 + (t : ℝ)) ^ (1 - 2 * c) :=
    (mul_le_mul_of_nonneg_left (by linarith only) (sq_nonneg _)).trans (h2.trans_le h3)
  calc _ = 4 * C ^ 2 * (((1 + (w : ℝ)) ^ (-c)) ^ 2 * w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **The Casimir operator and the two layers.** On all operators on `t ≤ q^ℓ` copies of a chain of `ℓ` sites, the product
of the Casimir operator with the layers `L L' L` is at most `q^ℓ · 4 C² (1 + t)^(1 - 2 c)`. -/
theorem hsRe_regionCas_sandwich_le {C c : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c)
    (hc : 2 * c ≤ 1) (hℓ : 2 ≤ ℓ) (ht : t ≤ q ^ ℓ) (m : ℕ) (X : Op ℓ q t) :
    hsRe X (regionCas (wholeRegion (Reg ℓ q)) (sandwichL q ℓ m t X)) ≤
      (q : ℝ) ^ ℓ * casConst C c t * hsRe X X := by
  let A : ∀ t : ℕ, Op ℓ q t →ₗ[ℂ] Op ℓ q t := fun t => regionCas (wholeRegion (Reg ℓ q))
  have hN : (Fintype.card (Reg ℓ q) : ℝ) = (q : ℝ) ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hN0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast (by omega : 0 < q)) ℓ
  have hL : ∀ (t p : ℕ), IsHSProjection (layerTwirlL q t ℓ p) := fun t p => PathGap.isHSProjection_layerTwirlL q t ℓ p
  have hAS : ∀ (t : ℕ) (Y : Op ℓ q t), A t (sandwichL q ℓ m t Y) = sandwichL q ℓ m t (A t Y) := fun t Y => by
    simp only [A, sandwichL_apply, regionCas_whole_layerTwirlL]
  have hAsymm : ∀ (t : ℕ) (Y Z : Op ℓ q t), ((A t Y)ᴴ * Z).trace = (Yᴴ * A t Z).trace := fun t Y Z =>
    trace_regionCas _ Y Z
  have hsymm : ∀ Y Z : Op ℓ q t, (((A t ∘ₗ sandwichL q ℓ m t) Y)ᴴ * Z).trace =
      (Yᴴ * (A t ∘ₗ sandwichL q ℓ m t) Z).trace := fun Y Z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hAsymm, sandwichL_apply, (hL t _).trace_symm, (hL t _).trace_symm,
      (hL t _).trace_symm, hAS, sandwichL_apply]
  have hB0 : 0 ≤ (q : ℝ) ^ ℓ * casConst C c t := mul_nonneg hN0.le (casConst_nonneg C c t)
  refine hsRe_le_of_eigenvalue_le (T := A t ∘ₗ sandwichL q ℓ m t) hsymm (fun x Y hY hx => ?_) X
  -- a joint eigenvector of the Casimir operator and the product
  obtain ⟨L, Z, -, hZ0, hZ1, hZ2⟩ := exists_joint_eigenvector (A := A t ∘ₗ sandwichL q ℓ m t) (B := A t)
    (fun W => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hAS, hAS, hAS]) (hAsymm t) (W := ⊤)
    (fun _ _ => Submodule.mem_top) Submodule.mem_top hY hx
  have hSZ : sandwichL q ℓ m t (A t Z) = (x : ℂ) • Z := by rw [← hAS]; exact hZ1
  by_cases hL0 : L = 0
  · -- then the product vanishes on `Z`
    rw [hZ2, hL0, Complex.ofReal_zero, zero_smul, map_zero] at hSZ
    have hx0 : (x : ℂ) = 0 := (smul_eq_zero.1 hSZ.symm).resolve_right hZ0
    rw [Complex.ofReal_eq_zero.1 hx0]
    exact hB0
  have hL0' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL0
  have hS : sandwichL q ℓ m t Z = ((x / L : ℝ) : ℂ) • Z := by
    rw [hZ2, map_smul] at hSZ
    rw [Complex.ofReal_div, div_eq_inv_mul, mul_smul, ← hSZ, smul_smul, inv_mul_cancel₀ hL0', one_smul]
  -- a traceless one on `w ≤ t` copies
  obtain ⟨w, hw, Y', hY', hY0, hA, hS'⟩ := exists_traceless_eigenvector (S₁ := A) (S₂ := sandwichL q ℓ m)
    (fun t r s W => contr_regionCas _ r s W)
    (fun t r s W => by simp only [sandwichL_apply, contr_layerTwirlL]) t Z hZ0 hZ2 hS
  have hpos : 0 < hsRe Y' Y' := hsRe_self_pos hY0
  have hLnn : 0 ≤ L := by
    have h1 := hsRe_regionCas_nonneg (wholeRegion (Reg ℓ q)) Y'
    rw [show regionCas (wholeRegion (Reg ℓ q)) Y' = (L : ℂ) • Y' from hA, hsRe_smul_right] at h1
    exact nonneg_of_mul_nonneg_left h1 hpos
  have hLle : L ≤ 2 * w * (q : ℝ) ^ ℓ + 2 * w * ((w : ℝ) - 1) := by
    have h1 := hsRe_regionCas_le (wholeRegion (Reg ℓ q)) Y'
    rw [show regionCas (wholeRegion (Reg ℓ q)) Y' = (L : ℂ) • Y' from hA, hsRe_smul_right, hN] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have hw1 : 1 ≤ w := by
    by_contra hw0
    obtain rfl : w = 0 := by omega
    rw [Nat.cast_zero] at hLle
    exact hL0 (le_antisymm (hLle.trans_eq (by ring)) hLnn)
  have hwN : (w : ℝ) ≤ (q : ℝ) ^ ℓ := by exact_mod_cast hw.trans ht
  have hLle' : L ≤ (q : ℝ) ^ ℓ * (4 * w) := by
    have h1 : (w : ℝ) * ((w : ℝ) - 1) ≤ w * (q : ℝ) ^ ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hwN]) (Nat.cast_nonneg w)
    linarith only [hLle, h1]
  -- its eigenvalue for the layers
  have hmu : x / L ≤ (C * (1 + (w : ℝ)) ^ (-c)) ^ 2 := by
    have h1 : hsRe Y' (sandwichL q ℓ m w Y') = x / L * hsRe Y' Y' := by rw [hS', hsRe_smul_right]
    rw [sandwichL_apply, hsRe_sandwich_eq (hL w _) (hL w _)] at h1
    have h2 : x / L * hsRe Y' Y' ≤ degreeNorm q C c w ^ 2 * hsRe Y' Y' := by
      rw [← h1]
      exact hsN_two_layers_le hq h hℓ hw1 m hY'
    refine (le_of_mul_le_mul_right h2 hpos).trans ?_
    have h3 : 0 ≤ C * (1 + (w : ℝ)) ^ (-c) := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
    exact pow_le_pow_left₀ (le_min (Real.exp_pos _).le h3) (min_le_right _ _) 2
  have hx' : x = L * (x / L) := by field_simp
  rw [hx']
  calc L * (x / L) ≤ L * (C * (1 + (w : ℝ)) ^ (-c)) ^ 2 := mul_le_mul_of_nonneg_left hmu hLnn
    _ ≤ (q : ℝ) ^ ℓ * (4 * w) * (C * (1 + (w : ℝ)) ^ (-c)) ^ 2 := mul_le_mul_of_nonneg_right hLle' (sq_nonneg _)
    _ = (q : ℝ) ^ ℓ * (4 * w * (C * (1 + (w : ℝ)) ^ (-c)) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_sq_rpow_le hc hw) hN0.le

end Chain

end StrongKDesign.GridDecay

end
