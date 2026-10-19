import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Box integral of a determinant, and telescoping to an alternant

Stage S1 of the Harish-Chandra proof (`hc_plan.md`, item 6).  Pure real analysis / linear
algebra, no probability.

* `integral_box_det`: multilinearity + Fubini identity `∫_box det[f_l(ν_j)] = det[∫ f_l]`.
* `det_telescope`: telescoping of a `(k+1)×(k+1)` "bordered with ones" determinant into a
  `k×k` determinant of differences, sign `+1`.
* `integral_box_det_rpow`: the power-function specialisation used downstream.
-/

namespace HC

open MeasureTheory Matrix

/-! ## Item 1: determinant integrated over a box -/

theorem integral_box_det {k : ℕ} (a b : Fin k → ℝ) (hab : ∀ j, a j ≤ b j)
    (f : Fin k → ℝ → ℝ) (hf : ∀ l j, IntervalIntegrable (f l) volume (a j) (b j)) :
    ∫ ν in Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)),
        (Matrix.of fun j l => f l (ν j)).det
      = (Matrix.of fun j l => ∫ x in (a j)..(b j), f l x).det := by
  classical
  set box : Set (Fin k → ℝ) := Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) with hbox
  have measurableSet_box : MeasurableSet box :=
    MeasurableSet.univ_pi fun j => measurableSet_Ioo
  -- the box measure is the product of the per-coordinate restricted Lebesgue measures
  have hres : (volume : Measure (Fin k → ℝ)).restrict box
      = Measure.pi (fun j => (volume : Measure ℝ).restrict (Set.Ioo (a j) (b j))) := by
    have hvol : (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) :=
      rfl
    rw [hbox, hvol, Measure.restrict_pi_pi]
  -- reindexing a product over `Fin k` along a permutation `σ`
  have hswap : ∀ (σ : Equiv.Perm (Fin k)) (g : Fin k → ℝ → ℝ) (ν : Fin k → ℝ),
      ∏ i, g i (ν (σ i)) = ∏ j, g (σ.symm j) (ν j) := by
    intro σ g ν
    exact Fintype.prod_equiv σ (fun i => g i (ν (σ i))) (fun j => g (σ.symm j) (ν j))
      (fun i => by simp)
  -- per-coordinate: restricted-Lebesgue integral over `Ioo a b` is the interval integral
  have hcoord : ∀ (j : Fin k) (g : ℝ → ℝ),
      ∫ x, g x ∂((volume : Measure ℝ).restrict (Set.Ioo (a j) (b j)))
        = ∫ x in (a j)..(b j), g x := by
    intro j g
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (hab j)]
  -- per-coordinate integrability on `Ioo a b`
  have hint : ∀ (j l : Fin k), Integrable (f l) ((volume : Measure ℝ).restrict (Set.Ioo (a j) (b j))) := by
    intro j l
    have h1 : IntegrableOn (f l) (Set.Ioc (a j) (b j)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab j)).mp (hf l j)
    have h2 : (volume : Measure ℝ).restrict (Set.Ioo (a j) (b j))
        = (volume : Measure ℝ).restrict (Set.Ioc (a j) (b j)) :=
      MeasureTheory.restrict_Ioo_eq_restrict_Ioc
    rw [h2]; exact h1
  -- Fubini, for a fixed permutation `σ`
  have hfubini : ∀ (σ : Equiv.Perm (Fin k)),
      ∫ ν in box, ∏ i, f i (ν (σ i)) = ∏ i, ∫ x in (a (σ i))..(b (σ i)), f i x := by
    intro σ
    have step1 : (fun ν : Fin k → ℝ => ∏ i, f i (ν (σ i)))
        = fun ν => ∏ j, f (σ.symm j) (ν j) := by
      funext ν; exact hswap σ f ν
    rw [show (∫ ν in box, ∏ i, f i (ν (σ i)))
          = ∫ ν, (∏ j, f (σ.symm j) (ν j)) ∂((volume : Measure (Fin k → ℝ)).restrict box) by
        rw [step1]]
    rw [hres, MeasureTheory.integral_fintype_prod_eq_prod]
    have step2 : (fun j => ∫ x, f (σ.symm j) x ∂((volume : Measure ℝ).restrict (Set.Ioo (a j) (b j))))
        = fun j => ∫ x in (a j)..(b j), f (σ.symm j) x := by
      funext j; exact hcoord j (f (σ.symm j))
    rw [step2, ← Equiv.prod_comp σ (fun j => ∫ x in (a j)..(b j), f (σ.symm j) x)]
    simp only [Equiv.symm_apply_apply]
  -- integrability of each Leibniz-sum term, for the sum/integral swap
  have hintσ : ∀ σ : Equiv.Perm (Fin k),
      Integrable (fun ν : Fin k → ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)))
        ((volume : Measure (Fin k → ℝ)).restrict box) := by
    intro σ
    have hprod : Integrable (fun ν : Fin k → ℝ => ∏ j, f (σ.symm j) (ν j))
        (Measure.pi (fun j => (volume : Measure ℝ).restrict (Set.Ioo (a j) (b j)))) :=
      MeasureTheory.Integrable.fintype_prod_dep (fun j => hint j (σ.symm j))
    rw [← hres] at hprod
    have heq2 : (fun ν : Fin k → ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)))
        = fun ν => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, f (σ.symm j) (ν j) := by
      funext ν; rw [hswap σ f ν]
    rw [heq2]
    exact hprod.const_mul _
  -- assemble via the Leibniz formula
  have hL : ∀ ν : Fin k → ℝ, (Matrix.of fun j l => f l (ν j)).det
      = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)) :=
    fun ν => Matrix.det_apply' _
  have hR : (Matrix.of fun j l => ∫ x in (a j)..(b j), f l x).det
      = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ)
          * ∏ i, ∫ x in (a (σ i))..(b (σ i)), f i x :=
    Matrix.det_apply' _
  have hsum1 : (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ)
        * ∏ i, ∫ x in (a (σ i))..(b (σ i)), f i x)
      = ∑ σ : Equiv.Perm (Fin k), ∫ ν in box, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)) :=
    Finset.sum_congr rfl (fun σ _ => by rw [MeasureTheory.integral_const_mul, hfubini σ])
  have hsum2 : (∑ σ : Equiv.Perm (Fin k), ∫ ν in box, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)))
      = ∫ ν in box, ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)) :=
    (MeasureTheory.integral_finsetSum Finset.univ (fun σ _ => hintσ σ)).symm
  have hsum3 : (∫ ν in box, ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (ν (σ i)))
      = ∫ ν in box, (Matrix.of fun j l => f l (ν j)).det :=
    setIntegral_congr_fun measurableSet_box (fun ν _ => (hL ν).symm)
  rw [hR, hsum1, hsum2, hsum3]

/-! ## Item 2: telescoping to an alternant, sign `+1` -/

/-- The `k×k` "difference" matrix telescopes into the `(k+1)×(k+1)` matrix with an extra column
of ones: row `j` of the bordered matrix is `(F_1(z_j), …, F_k(z_j), 1)`.  Sign `+1`, confirmed
numerically in `hc_checks/RESULTS.md` claim 6(b). -/
theorem det_telescope {k : ℕ} (F : Fin k → ℝ → ℝ) (z : Fin (k + 1) → ℝ) :
    (Matrix.of fun (j l : Fin k) => F l (z j.castSucc) - F l (z j.succ)).det
      = (Matrix.of fun (j l : Fin (k + 1)) =>
          (Fin.lastCases (1 : ℝ) (fun l' => F l' (z j)) l : ℝ)).det := by
  classical
  set G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l => F l (z j.castSucc) - F l (z j.succ)
    with hG
  set Hm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun j l => Fin.lastCases (1 : ℝ) (fun l' => F l' (z j)) l with hHm
  -- the unipotent row-difference matrix: `T = I - (superdiagonal shift)`
  set T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j => if i = j then (1 : ℝ) else if (i : ℕ) + 1 = (j : ℕ) then (-1 : ℝ) else 0
    with hT
  have hTapply : ∀ i j : Fin (k + 1),
      T i j = if i = j then (1 : ℝ) else if (i : ℕ) + 1 = (j : ℕ) then (-1 : ℝ) else 0 := by
    intro i j; rw [hT]; rfl
  -- `T` is upper triangular with unit diagonal, hence `det T = 1`
  have hTtri : T.IsUpperTriangular := by
    intro i j hji
    have hji' : (j : ℕ) < (i : ℕ) := hji
    rw [hTapply]
    split_ifs with h1 h2
    · exfalso; have hval := congrArg Fin.val h1; omega
    · exfalso; omega
    · rfl
  have hTdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hTtri]
    have : ∀ i : Fin (k + 1), T i i = 1 := by intro i; rw [hTapply]; simp
    simp [this]
  -- the matrix product `T * Hm` : row `k` is unchanged, rows `j < k` become `G`-rows padded
  -- with a `0` in the last column
  have hrowlast : ∀ l, (T * Hm) (Fin.last k) l = Hm (Fin.last k) l := by
    intro l
    rw [Matrix.mul_apply]
    have hsingle : ∑ p, T (Fin.last k) p * Hm p l = T (Fin.last k) (Fin.last k) * Hm (Fin.last k) l := by
      apply Finset.sum_eq_single
      · intro p _ hp
        have h1 : Fin.last k ≠ p := Ne.symm hp
        have hp' : (p : ℕ) < k + 1 := p.isLt
        have h2 : ¬(((Fin.last k : Fin (k + 1)) : ℕ) + 1 = (p : ℕ)) := by
          rw [Fin.val_last]; omega
        rw [hTapply, ite_eq_right h1, ite_eq_right h2, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, hTapply, ite_eq_left rfl, one_mul]
  have hrowcast : ∀ (i' : Fin k) (l : Fin (k + 1)),
      (T * Hm) i'.castSucc l = Hm i'.castSucc l - Hm i'.succ l := by
    intro i' l
    rw [Matrix.mul_apply]
    have hne : i'.castSucc ≠ i'.succ := by
      intro h
      have heq := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at heq
      omega
    have hval : ((i'.castSucc : Fin (k + 1)) : ℕ) + 1 = ((i'.succ : Fin (k + 1)) : ℕ) := by
      simp [Fin.val_castSucc, Fin.val_succ]
    have hsingle : ∑ p, T i'.castSucc p * Hm p l
        = T i'.castSucc i'.castSucc * Hm i'.castSucc l + T i'.castSucc i'.succ * Hm i'.succ l := by
      have hsub : ∑ p ∈ ({i'.castSucc, i'.succ} : Finset (Fin (k + 1))), T i'.castSucc p * Hm p l
          = ∑ p : Fin (k + 1), T i'.castSucc p * Hm p l :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro p _ hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          have h1 : i'.castSucc ≠ p := fun h => hp.1 h.symm
          have h2 : ¬(((i'.castSucc : Fin (k + 1)) : ℕ) + 1 = (p : ℕ)) := by
            intro hc
            exact hp.2 (Fin.ext (by omega))
          rw [hTapply, ite_eq_right h1, ite_eq_right h2, zero_mul])
      rw [← hsub, Finset.sum_pair hne]
    rw [hsingle]
    have hd1 : T i'.castSucc i'.castSucc = 1 := by rw [hTapply]; simp
    have hd2 : T i'.castSucc i'.succ = -1 := by rw [hTapply, ite_eq_right hne, ite_eq_left hval]
    rw [hd1, hd2]; ring
  -- the block structure of `T * Hm` at column `l = Fin.last k`
  have hcollast : ∀ i, (T * Hm) i (Fin.last k) = if i = Fin.last k then 1 else 0 := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [hrowlast]
      have h1 : Hm (Fin.last k) (Fin.last k) = 1 := by rw [hHm]; simp
      rw [h1, ite_eq_left rfl]
    · rw [hrowcast]
      have h1 : Hm i'.castSucc (Fin.last k) = 1 := by rw [hHm]; simp
      have h2 : Hm i'.succ (Fin.last k) = 1 := by rw [hHm]; simp
      have hlt : i'.castSucc ≠ Fin.last k := by
        intro h
        have heq := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at heq
        have hb : (i' : ℕ) < k := i'.isLt
        omega
      rw [h1, h2, ite_eq_right hlt]; ring
  -- the top-left `k×k` block of `T * Hm` is exactly `G`
  have hblock : ∀ i' l' : Fin k, (T * Hm) i'.castSucc l'.castSucc = G i' l' := by
    intro i' l'
    rw [hrowcast]
    have h1 : Hm i'.castSucc l'.castSucc = F l' (z i'.castSucc) := by rw [hHm]; simp
    have h2 : Hm i'.succ l'.castSucc = F l' (z i'.succ) := by rw [hHm]; simp
    rw [h1, h2, hG]; rfl
  -- `det (T * Hm) = G.det` via Laplace expansion along column `Fin.last k`
  have hcol : (T * Hm).det = G.det := by
    rw [Matrix.det_succ_column _ (Fin.last k)]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ Fin.last k →
        (-1 : ℝ) ^ ((i : ℕ) + (Fin.last k : ℕ)) * (T * Hm) i (Fin.last k)
          * ((T * Hm).submatrix i.succAbove (Fin.last k).succAbove).det = 0 := by
      intro i _ hi
      rw [hcollast, ite_eq_right hi]; ring
    rw [Finset.sum_eq_single (Fin.last k) hzero (fun h => absurd (Finset.mem_univ _) h)]
    rw [hcollast, ite_eq_left rfl]
    have hsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 :=
      Even.neg_one_pow ⟨(Fin.last k : ℕ), rfl⟩
    rw [hsign, one_mul, one_mul]
    have hsub : (T * Hm).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = G := by
      ext i' l'
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      exact hblock i' l'
    rw [hsub]
  -- assemble
  rw [← hcol, Matrix.det_mul, hTdet, one_mul]

/-! ## Item 3: the power-function specialisation -/

/-- Specialisation of `integral_box_det` and `det_telescope` to `f l x = x ^ γ l` (real
`rpow`), for `z` strictly decreasing and positive: this is the box integral appearing in the
Dixon–Anderson / Harish-Chandra recursion. -/
theorem integral_box_det_rpow {k : ℕ} (z : Fin (k + 1) → ℝ) (hz : StrictAnti z)
    (hzlast : 0 < z (Fin.last k)) (γ : Fin k → ℝ) (hγ : ∀ l, γ l ≠ -1) :
    ∫ ν in Set.pi Set.univ (fun j : Fin k => Set.Ioo (z j.succ) (z j.castSucc)),
        (Matrix.of fun j l => ν j ^ γ l).det
      = (∏ l, (γ l + 1)⁻¹)
          * (Matrix.of fun (j l : Fin (k + 1)) =>
              z j ^ (Fin.lastCases (0 : ℝ) (fun l' => γ l' + 1) l : ℝ)).det := by
  classical
  have hzpos : ∀ j : Fin (k + 1), 0 < z j := fun j =>
    lt_of_lt_of_le hzlast (hz.antitone (Fin.le_last j))
  have hab : ∀ j : Fin k, z j.succ ≤ z j.castSucc :=
    fun j => hz.antitone (Fin.castSucc_lt_succ (i := j)).le
  have hf : ∀ (l : Fin k) (j : Fin k),
      IntervalIntegrable (fun x : ℝ => x ^ γ l) volume (z j.succ) (z j.castSucc) := by
    intro l j
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hab j)]
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (hzpos j.succ) hx.1
    exact (Real.continuousAt_rpow_const x (γ l) (Or.inl hxpos.ne')).continuousWithinAt
  have hkey := integral_box_det (fun j => z j.succ) (fun j => z j.castSucc) hab
    (fun l x => x ^ γ l) hf
  rw [hkey]
  have hentry : ∀ j l : Fin k,
      (∫ x in (z j.succ)..(z j.castSucc), x ^ γ l)
        = (γ l + 1)⁻¹ * ((z j.castSucc) ^ (γ l + 1) - (z j.succ) ^ (γ l + 1)) := by
    intro j l
    have h0 : (0 : ℝ) ∉ Set.uIcc (z j.succ) (z j.castSucc) := by
      rw [Set.uIcc_of_le (hab j)]
      intro h
      exact absurd h.1 (not_le.mpr (hzpos j.succ))
    rw [integral_rpow (Or.inr ⟨hγ l, h0⟩), div_eq_inv_mul]
  have hstep1 : (Matrix.of fun j l : Fin k => ∫ x in (z j.succ)..(z j.castSucc), x ^ γ l)
      = Matrix.of fun j l : Fin k =>
          (γ l + 1)⁻¹ * ((z j.castSucc) ^ (γ l + 1) - (z j.succ) ^ (γ l + 1)) := by
    ext j l; exact hentry j l
  rw [hstep1]
  have hdmr := Matrix.det_mul_row (fun l : Fin k => (γ l + 1)⁻¹)
    (Matrix.of fun j l : Fin k => (z j.castSucc) ^ (γ l + 1) - (z j.succ) ^ (γ l + 1))
  simp only [Matrix.of_apply] at hdmr
  rw [hdmr]
  have htel := det_telescope (fun l x => x ^ (γ l + 1)) z
  have hmatch : (Matrix.of fun (j l : Fin (k + 1)) =>
        (Fin.lastCases (1 : ℝ) (fun l' => (z j) ^ (γ l' + 1)) l : ℝ))
      = Matrix.of fun (j l : Fin (k + 1)) =>
          z j ^ (Fin.lastCases (0 : ℝ) (fun l' => γ l' + 1) l : ℝ) := by
    ext j l
    refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp
    · simp
  rw [htel, hmatch]

end HC

#print axioms HC.integral_box_det
#print axioms HC.det_telescope
#print axioms HC.integral_box_det_rpow
