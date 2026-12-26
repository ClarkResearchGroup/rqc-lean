import Designs.LowerBounds.RelativeMixed.Statement
import Designs.Model.RandomSchedule
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Operational.Relative
import Designs.TwoCopies.Criteria.MixedLower
import Designs.TwoCopies.SupportCoupling.Coupling
import Designs.TwoCopies.VoterReduction.LightConeProof

/-!
# Relative error with one forward and one conjugate query forces order `n` gates across every cut: proofs

The statements are in `Statement.lean`.

The test: for a Pauli string `s` supported in `A`, the weight of `Uᴴ P_s U` on the nonidentity strings supported in `A`
is a sum of squared moduli of linear functions of `U ⊗ Ū`. The hypothesis `SecRelUpper μ 1 1 C` therefore bounds its
average by `C` times the Haar average `(Q^|A| − 1)/(Q^n − 1)`, `Q = q²`. By duality the average over the gates is the
probability that the voter model started from the complement of `A` does not meet the support of `s` at the end. This
gives one bound for every set `A` and every nonempty `T ⊆ A` (`mean_avoid_le`):
`𝔼_X ℙ(the voter set started from Aᶜ avoids T) ≤ C (Q^|A| − 1)/(Q^n − 1)`.

For a fixed list of gates the probability is at least `(Q+1)^(−t_A)` (`le_ex_avoid`): only a gate across `A` can bring
the voter set into `A`, and with probability at least `1/(Q+1)` it does not. This proves `MixedCutBound`. On the open
chain, with `A = T` the last site, the voter set is a domain wall; see `Designs/LowerBounds/ChainDepth/Relative.lean`.

## Main results

* `mean_avoid_le`: the bound for every `A` and `T`.
* `mixedCutBound`, `mixedFixedBound`, `mixedRandomBound`, `mixedIidBound`: the four statements.
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

open StrongDesign StrongDesign.MixedLower

namespace StrongKDesign

/-- Row or column index of the Choi matrix in the sector `(1, 1)`: an output and an input basis label of `U ⊗ Ū`. -/
abbrev MixedIdx (n q : ℕ) := PReg n q 1 1 × PReg n q 1 1

end StrongKDesign

namespace StrongKDesign.RelativeMixed

variable {n q : ℕ}

/-! ## The linear functional -/

/-- A sum over the labels of `U ⊗ Ū` is a sum over the label of `U` and the label of `Ū`. -/
theorem sum_preg (g : Reg n q → Reg n q → ℂ) : ∑ x : PReg n q 1 1, g (x.1 0) (x.2 0) = ∑ a, ∑ b, g a b := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Reg n q)) _ _ fun a => ?_
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Reg n q)) _ _ fun b => rfl

/-- The coefficients of the linear functional `U ↦ tr(Mᴴ Uᴴ P U)` of `U ⊗ Ū`. -/
def coeff (M P : Matrix (Reg n q) (Reg n q) ℂ) (k : MixedIdx n q) : ℂ :=
  star (M (k.2.2 0) (k.2.1 0)) * P (k.1.2 0) (k.1.1 0)

theorem sum_coeff (M P U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ k : MixedIdx n q, coeff M P k * parRep 1 1 U k.1 k.2 = (Mᴴ * (Uᴴ * P * U)).trace := by
  have hrep : ∀ x y : PReg n q 1 1, parRep 1 1 U x y = U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0)) := by
    intro x y
    simp [parRep]
  rw [Fintype.sum_prod_type]
  simp only [coeff, hrep]
  have h1 : ∀ x : PReg n q 1 1,
      ∑ y : PReg n q 1 1, star (M (y.2 0) (y.1 0)) * P (x.2 0) (x.1 0) *
          (U (x.1 0) (y.1 0) * star (U (x.2 0) (y.2 0))) =
        ∑ k, ∑ i, star (M i k) * P (x.2 0) (x.1 0) * (U (x.1 0) k * star (U (x.2 0) i)) := fun x =>
    sum_preg fun k i => star (M i k) * P (x.2 0) (x.1 0) * (U (x.1 0) k * star (U (x.2 0) i))
  simp only [h1]
  rw [sum_preg fun l j => ∑ k, ∑ i, star (M i k) * P j l * (U l k * star (U j i))]
  have h2 : (Mᴴ * (Uᴴ * P * U)).trace = ∑ k, ∑ i, ∑ l, ∑ j, star (M i k) * P j l * (U l k * star (U j i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  calc ∑ l, ∑ j, ∑ k, ∑ i, star (M i k) * P j l * (U l k * star (U j i))
      = ∑ p : Reg n q × Reg n q, ∑ r : Reg n q × Reg n q,
          star (M r.2 r.1) * P p.2 p.1 * (U p.1 r.1 * star (U p.2 r.2)) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ r : Reg n q × Reg n q, ∑ p : Reg n q × Reg n q,
          star (M r.2 r.1) * P p.2 p.1 * (U p.1 r.1 * star (U p.2 r.2)) := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The coefficient of the Pauli string `a` in `Uᴴ P U`, as a linear function of `U ⊗ Ū`. -/
def pcCoeff [NeZero q] (P : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) (k : MixedIdx n q) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ * coeff (pauli a) P k

theorem sum_pcCoeff [NeZero q] (P U : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) :
    ∑ k, pcCoeff P a k * parRep 1 1 U k.1 k.2 = pc (Uᴴ * P * U) a := by
  simp only [pcCoeff, mul_assoc, ← Finset.mul_sum, sum_coeff, pc]

/-- The hypothesis bounds the average of `|f|²`, for every linear function `f` of `U ⊗ Ū`. -/
theorem mean_le_haar {X : RandomSchedule n} {C : ℝ} (h : SecRelUpper (randLaw q X) 1 1 C) (w : MixedIdx n q → ℂ) :
    (X.mean fun S => ∫ g, ‖∑ k, w k * parRep 1 1 (circuit S.get g) k.1 k.2‖ ^ 2 ∂gateMeasure q S.length) ≤
      C * ∫ U, ‖∑ k, w k * parRep 1 1 (U : Matrix (Reg n q) (Reg n q) ℂ) k.1 k.2‖ ^ 2 ∂haar (Reg n q) := by
  have hz : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      Complex.normSq (secForm (p := 1) (p' := 1) (star w) U) = ‖∑ k, w k * parRep 1 1 U k.1 k.2‖ ^ 2 := by
    intro U
    rw [Complex.normSq_eq_norm_sq]
    simp only [secForm, Pi.star_apply, star_star]
  have hform : ∀ ν : Measure (UG (Reg n q)), formAvg (p := 1) (p' := 1) ν (star w) =
      ∫ U : UG (Reg n q), ‖∑ k, w k * parRep 1 1 (U : Matrix (Reg n q) (Reg n q) ℂ) k.1 k.2‖ ^ 2 ∂ν := by
    intro ν
    unfold formAvg
    simp only [hz]
  have hs : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ∑ k : MixedIdx n q, w k * parRep 1 1 U k.1 k.2 :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_parRep_apply 1 1 k.1 k.2 continuous_id)
  have hc : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ =>
      ‖∑ k : MixedIdx n q, w k * parRep 1 1 U k.1 k.2‖ ^ 2 := hs.norm.pow 2
  have hlaw := isLawOf_scheduleLaw (q := q) X _ hc
  have h1 := ((isLawOf_scheduleLaw (q := q) X).secRelUpper_iff 1 1 C).1 h (star w)
  rw [hform, hform] at h1
  exact le_trans (le_of_eq hlaw.symm) h1

/-! ## The voter model from the complement of a set -/

/-- The indicator that the set `D` does not meet `T`. -/
def avoid (T D : Finset (Fin n)) : ℝ := if Disjoint T D then 1 else 0

theorem avoid_nonneg (T D : Finset (Fin n)) : 0 ≤ avoid T D := by
  unfold avoid
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem cutGates_cons (A : Finset (Fin n)) (e : Edge n) (S : List (Edge n)) :
    cutGates A (e :: S) = cutGates A S + if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else 1 := by
  unfold cutGates
  rw [List.countP_cons]
  by_cases h : (e.1.1 ∈ A ↔ e.1.2 ∈ A)
  · simp [h]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]

/-- The voter model started outside `A` avoids every `T ⊆ A` at the end with probability at least `(q²+1)^(−t_A)`. -/
theorem le_ex_avoid (q : ℕ) {A T : Finset (Fin n)} (hT : T ⊆ A) (S : List (Edge n)) :
    ∀ V : Finset (Fin n), Disjoint A V → (((q : ℝ) ^ 2 + 1) ^ cutGates A S)⁻¹ ≤ Coins.ex q S V (avoid T) := by
  have hx : ∀ x : ℝ, x = coefP q * x + (1 - coefP q) * x := fun x => by ring
  have hQ : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  induction S with
  | nil =>
    intro V hV
    have h : avoid T V = 1 := ite_eq_left (hV.mono_left hT)
    rw [Coins.ex_nil, h]
    simp [cutGates]
  | cons e S ih =>
    intro V hV
    by_cases hc : IsConflict V e
    · have h2 := ih (Coins.step V e false) (by
        rw [Coins.step_false hc]
        exact hV.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      rw [Coins.ex_cons, cutGates_cons]
      by_cases hA : (e.1.1 ∈ A ↔ e.1.2 ∈ A)
      · -- one end is in `V`, so both ends are outside `A`
        have ha : e.1.1 ∉ A ∧ e.1.2 ∉ A := by
          rcases hc with ⟨hv, -⟩ | ⟨-, hv⟩
          · have h := Finset.disjoint_right.1 hV hv
            exact ⟨h, fun h' => h (hA.2 h')⟩
          · have h := Finset.disjoint_right.1 hV hv
            exact ⟨fun h' => h (hA.1 h'), h⟩
        have h1 := ih (Coins.step V e true) (by
          rw [Coins.step_true hc, Finset.disjoint_insert_right, Finset.disjoint_insert_right]
          exact ⟨ha.1, ha.2, hV⟩)
        rw [ite_eq_left hA, add_zero]
        exact le_trans (le_of_eq (hx _)) (add_le_add (mul_le_mul_of_nonneg_left h1 (Coins.coefP_nonneg q))
          (mul_le_mul_of_nonneg_left h2 (Coins.one_sub_coefP_nonneg q)))
      · have hp : 1 - coefP q = ((q : ℝ) ^ 2 + 1)⁻¹ := by
          rw [Graphical.one_sub_coefP, coefB, one_div]
        rw [ite_eq_right hA, pow_succ ((q : ℝ) ^ 2 + 1) (cutGates A S), mul_inv, hp,
          mul_comm (((q : ℝ) ^ 2 + 1) ^ cutGates A S)⁻¹]
        exact le_trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hQ.le))
          (le_add_of_nonneg_left (mul_nonneg (Coins.coefP_nonneg q) (Coins.ex_nonneg q S _ (avoid_nonneg T))))
    · have hle : cutGates A S ≤ cutGates A (e :: S) := by
        rw [cutGates_cons]
        exact Nat.le_add_right _ _
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
      rw [Coins.ex_cons, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc, ← hx]
      exact le_trans (inv_anti₀ (pow_pos hQ _) (pow_le_pow_right₀ h1 hle)) (ih V hV)

/-! ## The weight of a Pauli string on a set of sites -/

section Chain

variable [NeZero q]

/-- The nonidentity Pauli strings supported in `A`. -/
def inside (q : ℕ) [NeZero q] (A : Finset (Fin n)) : Finset (PString n q) := (trivialOn q Aᶜ).erase 0

theorem mem_inside {A : Finset (Fin n)} {s : PString n q} : s ∈ inside q A ↔ s ≠ 0 ∧ ∀ i, i ∉ A → s i = 0 := by
  simp [inside, trivialOn]

theorem card_inside (A : Finset (Fin n)) : ((inside q A).card : ℝ) = ((q : ℝ) ^ 2) ^ A.card - 1 := by
  have h0 : (0 : PString n q) ∈ trivialOn q Aᶜ := by simp [trivialOn]
  have hA : n - Aᶜ.card = A.card := by
    have h1 := A.card_le_univ
    rw [Finset.card_compl]
    simp only [Fintype.card_fin] at h1 ⊢
    omega
  have h1 : 1 ≤ (q * q) ^ A.card := Nat.one_le_pow _ _ (Nat.mul_pos (NeZero.pos q) (NeZero.pos q))
  rw [inside, Finset.card_erase_of_mem h0, card_trivialOn, hA, Nat.cast_sub h1]
  push_cast
  ring

/-- A string lies in `inside q A` if and only if its support is nonempty and does not meet the complement of `A`. -/
theorem mem_inside_iff_supp {A : Finset (Fin n)} {a : PString n q} :
    a ∈ inside q A ↔ (supp a).Nonempty ∧ Disjoint (supp a) Aᶜ := by
  rw [mem_inside]
  refine and_congr ⟨fun h => ?_, ?_⟩ ⟨fun h => ?_, fun h i hi => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, mem_supp.2 hi⟩
  · rintro ⟨i, hi⟩ h0
    exact mem_supp.1 hi (congrFun h0 i)
  · exact Finset.disjoint_left.2 fun i hi hiA => mem_supp.1 hi (h i (Finset.mem_compl.1 hiA))
  · by_contra hne
    exact Finset.disjoint_left.1 h (mem_supp.2 hne) (Finset.mem_compl.2 hi)

/-- **Duality.** The probability that a string is supported in `A` after the gates is the probability that the voter
model started from the complement of `A` avoids the support of the string at the end. -/
theorem sum_inside_circuitKernel (hq : 2 ≤ q) (A : Finset (Fin n)) (S : List (Edge n)) {s : PString n q}
    (hs : (supp s).Nonempty) :
    ∑ a ∈ inside q A, circuitKernel S.get s a = Coins.ex q S Aᶜ (avoid (supp s)) := by
  let φ : Finset (Fin n) → ℝ := fun T => if T.Nonempty ∧ Disjoint T Aᶜ then 1 else 0
  have h1 : ∑ a ∈ inside q A, circuitKernel S.get s a = ∑ a, circuitKernel S.get s a * φ (supp a) := by
    have h : ∀ a, circuitKernel S.get s a * φ (supp a) = if a ∈ inside q A then circuitKernel S.get s a else 0 := by
      intro a
      by_cases ha : a ∈ inside q A
      · have h0 : φ (supp a) = 1 := ite_eq_left (mem_inside_iff_supp.1 ha)
        rw [ite_eq_left ha, h0, mul_one]
      · have h0 : φ (supp a) = 0 := ite_eq_right fun h' => ha (mem_inside_iff_supp.2 h')
        rw [ite_eq_right ha, h0, mul_zero]
    simp only [h, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ a, circuitKernel S.get s a * φ (supp a) = ∑ T, suppKernel q S.get (supp s) T * φ T :=
    sum_circuitKernel_supp hq S.get s φ
  have h3 : ∑ T, suppKernel q S.get (supp s) T * φ T =
      Graphical.markEx q S.length fun m => φ (Graphical.suppMap S.get m (supp s)) :=
    Graphical.suppKernel_sum q S.get (supp s) φ
  have h4 : (fun m => φ (Graphical.suppMap S.get m (supp s))) =
      fun m => avoid (supp s) (Graphical.voterMap S.get m Aᶜ) := by
    funext m
    have hd : Disjoint (Graphical.suppMap S.get m (supp s)) Aᶜ ↔
        Disjoint (supp s) (Graphical.voterMap S.get m Aᶜ) := by
      rw [← not_iff_not, Finset.not_disjoint_iff, Finset.not_disjoint_iff]
      exact Graphical.duality S.get m (supp s) Aᶜ
    by_cases h : Disjoint (supp s) (Graphical.voterMap S.get m Aᶜ)
    · have h0 : φ (Graphical.suppMap S.get m (supp s)) = 1 :=
        ite_eq_left ⟨suppMap_nonempty S.get m hs, hd.2 h⟩
      rw [h0, avoid, ite_eq_left h]
    · have h0 : φ (Graphical.suppMap S.get m (supp s)) = 0 := ite_eq_right fun h' => h (hd.1 h'.2)
      rw [h0, avoid, ite_eq_right h]
  have h5 : ∑ D, voterKernel q S.get Aᶜ D * avoid (supp s) D =
      Graphical.markEx q S.length fun m => avoid (supp s) (Graphical.voterMap S.get m Aᶜ) :=
    Graphical.voterKernel_sum q S.get Aᶜ (avoid (supp s))
  have h6 := Coins.ex_ofFn_eq q S.get Aᶜ (avoid (supp s))
  rw [List.ofFn_get] at h6
  exact h1.trans (h2.trans (h3.trans ((congrArg (Graphical.markEx q S.length) h4).trans (h5.symm.trans h6.symm))))

/-- Every set of sites is the support of a Pauli string. -/
theorem exists_supp_eq (hq : 2 ≤ q) (T : Finset (Fin n)) : ∃ s : PString n q, supp s = T := by
  let lab : Fin q × Fin q := (⟨1, by omega⟩, 0)
  have hlab : lab ≠ 0 := by
    intro h
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp [lab] at this
  let s : PString n q := fun y => if y ∈ T then lab else 0
  refine ⟨s, ?_⟩
  ext y
  by_cases hy : y ∈ T <;> simp [mem_supp, s, hy, hlab]

/-- The second moments of the entries of `Uᴴ P_s U` over the gates, for every list of gates. -/
theorem integral_entry_mul (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s : PString n q) (i k j l : Reg n q) :
    ∫ g, ((circuit S g)ᴴ * pauli s * circuit S g) i k * star (((circuit S g)ᴴ * pauli s * circuit S g) j l)
        ∂gateMeasure q L =
      ∑ b, (circuitKernel S s b : ℂ) * (pauli b i k * star (pauli b j l)) := by
  have h := circ_twirl_conj hq L S s s (Matrix.single k l (1 : ℂ))
  rw [sum_diag (G := circuitKernel S) s
    (fun p => by rw [circuitKernel_eq]; exact pairKernelL_diag _ s p)] at h
  have h' := congrFun (congrFun h i) j
  simp only [circAvgMat, Matrix.of_apply, sandwich_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h'
  exact h'

omit [NeZero q] in
/-- `pc M a` as a sum over the entries of `M`. -/
theorem pc_eq_sum (M : Matrix (Reg n q) (Reg n q) ℂ) (a : PString n q) :
    pc M a = ((q : ℂ) ^ n)⁻¹ * ∑ x : Reg n q × Reg n q, star (pauli a x.1 x.2) * M x.1 x.2 := by
  rw [pc, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The average over the gates of the weight of `Uᴴ P_s U` on the string `a`. -/
theorem integral_pc_sq (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s a : PString n q) :
    ∫ g, ‖pc ((circuit S g)ᴴ * pauli s * circuit S g) a‖ ^ 2 ∂gateMeasure q L = circuitKernel S s a := by
  set M := fun g : Fin L → UG (Fin q × Fin q) => (circuit S g)ᴴ * pauli s * circuit S g with hM
  have hcont : Continuous M :=
    ((continuous_circuit S).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul (continuous_circuit S)
  have hint : ∀ x y : Reg n q × Reg n q,
      Integrable (fun g => M g x.1 x.2 * star (M g y.1 y.2)) (gateMeasure q L) := fun x y =>
    integrable_gate_of_continuous ((hcont.matrix_elem _ _).mul (hcont.matrix_elem _ _).star)
  set c : ℂ := ((q : ℂ) ^ n)⁻¹ with hc
  set α : Reg n q × Reg n q → ℂ := fun x => c * star (pauli a x.1 x.2) with hα
  have hsq : ∀ g, ((‖pc (M g) a‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, α x * star (α y) * (M g x.1 x.2 * star (M g y.1 y.2)) := by
    intro g
    have h : pc (M g) a = ∑ x : Reg n q × Reg n q, α x * M g x.1 x.2 := by
      rw [pc_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hα, hc]; ring
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, h, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul']
    ring
  have hpc : ∀ b : PString n q, ∑ x : Reg n q × Reg n q, α x * pauli b x.1 x.2 = if a = b then 1 else 0 := by
    intro b
    have h : ∑ x : Reg n q × Reg n q, α x * pauli b x.1 x.2 = pc (pauli b) a := by
      rw [pc_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hα, hc]; ring
    have horth : ((pauli a)ᴴ * pauli b).trace = if a = b then (q : ℂ) ^ n else 0 :=
      Rqc.trace_conjTranspose_pauliStr_mul a b
    rw [h, pc, horth]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    · rw [mul_zero]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  change ∫ g, ((‖pc (M g) a‖ ^ 2 : ℝ) : ℂ) ∂gateMeasure q L = _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hint x y).const_mul _]
  simp_rw [integral_finsetSum _ fun y _ => (hint _ y).const_mul _, integral_const_mul, hM,
    integral_entry_mul hq S s]
  have h : ∀ x y : Reg n q × Reg n q,
      α x * star (α y) * (∑ b, (circuitKernel S s b : ℂ) * (pauli b x.1 x.2 * star (pauli b y.1 y.2))) =
        ∑ b, (circuitKernel S s b : ℂ) * ((α x * pauli b x.1 x.2) * star (α y * pauli b y.1 y.2)) := by
    intro x y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul' (α y)]
    ring
  simp only [h]
  have h2 : ∀ b : PString n q, ∑ x : Reg n q × Reg n q, ∑ y : Reg n q × Reg n q,
      (circuitKernel S s b : ℂ) * ((α x * pauli b x.1 x.2) * star (α y * pauli b y.1 y.2)) =
        if a = b then (circuitKernel S s b : ℂ) else 0 := by
    intro b
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← star_sum, hpc]
    split_ifs <;> simp
  have h3 : ∀ F : Reg n q × Reg n q → Reg n q × Reg n q → PString n q → ℂ,
      ∑ x, ∑ y, ∑ b, F x y b = ∑ b, ∑ x, ∑ y, F x y b := by
    intro F
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [h3]
  simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]


/-- The Haar average of the weight on `inside q A` is `(Q^|A| − 1)/(Q^n − 1)` with `Q = q²`. -/
theorem sum_haar (hq : 2 ≤ q) (hn : 1 ≤ n) (A : Finset (Fin n)) {s : PString n q} (hs : s ≠ 0) :
    ∑ a ∈ inside q A,
        ∫ U, ‖pc ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * pauli s * (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
          ∂haar (Reg n q) =
      (((q : ℝ) ^ 2) ^ A.card - 1) / (((q : ℝ) ^ 2) ^ n - 1) := by
  obtain ⟨x, h1, h2⟩ := hasExp_of_mixed hq hn s (inside q A) Query.fwd Query.adj (by decide)
  simp only [reduceCtorEq, or_false, ↓reduceIte] at h1
  have hint : ∀ a : PString n q, Integrable (fun U : UG (Reg n q) =>
      ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2) (haar (Reg n q)) := by
    intro a
    refine Rqc.integrable_of_continuous _ (Continuous.pow (Continuous.norm ?_) 2)
    have h : Continuous fun U : UG (Reg n q) => tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ) :=
      (continuous_tw1 s).comp continuous_subtype_val
    unfold pc
    exact continuous_const.mul (continuous_const.matrix_mul h).matrix_trace
  change ∑ a ∈ inside q A, ∫ U : UG (Reg n q), ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
    ∂haar (Reg n q) = _
  rw [← integral_finsetSum _ fun a _ => hint a]
  have h3 : ∫ U : UG (Reg n q), ∑ a ∈ inside q A, ‖pc (tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) a‖ ^ 2
      ∂haar (Reg n q) = ∑ a ∈ inside q A, haarKernel s a := by
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => (h1 _ U.2).symm)
  have h4 : ∀ a ∈ inside q A, haarKernel s a = 1 / (((q : ℝ) ^ 2) ^ n - 1) := by
    intro a ha
    unfold haarKernel
    rw [ite_eq_right hs, ite_eq_right (mem_inside.mp ha).1, pow_mul]
  rw [h3, Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul, card_inside, mul_one_div]

/-- **One bound for all sets.** If the channel of `U ⊗ Ū` is at most `C` times the Haar one, then for `∅ ≠ T ⊆ A` the
probability that the voter model started from the complement of `A` avoids `T` at the end is on average at most
`C (Q^|A| − 1)/(Q^n − 1)` with `Q = q²`. -/
theorem mean_avoid_le (hq : 2 ≤ q) {X : RandomSchedule n} {C : ℝ} (hrel : SecRelUpper (randLaw q X) 1 1 C)
    {A T : Finset (Fin n)} (hT : T.Nonempty) (hTA : T ⊆ A) :
    (X.mean fun S => Coins.ex q S Aᶜ (avoid T)) ≤
      C * ((((q : ℝ) ^ 2) ^ A.card - 1) / (((q : ℝ) ^ 2) ^ n - 1)) := by
  have hn : 1 ≤ n := by
    obtain ⟨u, -⟩ := hT
    have := u.2
    omega
  obtain ⟨s, rfl⟩ := exists_supp_eq hq T
  have hs : s ∈ inside q A := mem_inside_iff_supp.2
    ⟨hT, Finset.disjoint_left.2 fun i hi hiA => Finset.mem_compl.1 hiA (hTA hi)⟩
  have hsum := Finset.sum_le_sum (s := inside q A) fun a _ => mean_le_haar hrel (pcCoeff (pauli s) a)
  simp only [sum_pcCoeff] at hsum
  rw [← Finset.mul_sum, sum_haar hq hn A (mem_inside.mp hs).1, ← X.mean_sum] at hsum
  simp only [integral_pc_sq hq] at hsum
  refine le_trans (le_of_eq ?_) hsum
  exact congrArg X.mean (funext fun S => (sum_inside_circuitKernel hq A S hT).symm)

end Chain

end RelativeMixed

open RelativeMixed

/-! ## The four bounds -/

/-- **Every cut is crossed** (`MixedCutBound`). -/
theorem mixedCutBound : MixedCutBound := by
  intro n q hq X C hrel A hA _
  have : NeZero q := ⟨by omega⟩
  exact le_trans (X.mean_mono fun S => le_ex_avoid q (Finset.Subset.refl A) S Aᶜ disjoint_compl_right)
    (mean_avoid_le hq hrel hA (Finset.Subset.refl A))

namespace RelativeMixed

/-- A gate acts across the set `{v}` if and only if it acts on `v`. -/
theorem cutGates_singleton (v : Fin n) (S : List (Edge n)) : cutGates {v} S = siteGates v S := by
  unfold cutGates siteGates
  refine List.countP_congr fun e _ => ?_
  simp only [Finset.mem_singleton, decide_eq_true_eq]
  constructor
  · intro h
    by_contra h'
    rw [not_or] at h'
    exact h (iff_of_false h'.1 h'.2)
  · rintro (h | h) hi
    · exact e.2 (h.trans (hi.mp h).symm)
    · exact e.2 ((hi.mpr h).trans h.symm)

/-- Every gate acts on two sites. -/
theorem sum_siteGates (S : List (Edge n)) : ∑ v, siteGates v S = 2 * S.length := by
  induction S with
  | nil => simp [siteGates]
  | cons e S ih =>
    have h : ∑ v : Fin n, (if decide (e.1.1 = v ∨ e.1.2 = v) = true then 1 else 0) = 2 := by
      simp only [decide_eq_true_eq]
      rw [← Finset.card_filter]
      have h' : (Finset.univ.filter fun v => e.1.1 = v ∨ e.1.2 = v) = {e.1.1, e.1.2} := by
        ext v
        simp [eq_comm]
      rw [h', Finset.card_pair e.2]
    have h2 : ∀ v, siteGates v (e :: S) = siteGates v S + if decide (e.1.1 = v ∨ e.1.2 = v) = true then 1 else 0 :=
      fun v => List.countP_cons
    simp only [h2, Finset.sum_add_distrib, ih, h, List.length_cons]
    ring

/-- The expected number of gates at the site `v`. -/
theorem mixedGateBound_le_mean (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n) (C : ℝ)
    (hrel : SecRelUpper (randLaw q X) 1 1 C) (v : Fin n) :
    mixedGateBound n q C ≤ X.mean fun S => (siteGates v S : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : ({v} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h := mixedCutBound n q hq X C hrel {v} (Finset.singleton_nonempty v) hv
  rw [Finset.card_singleton, pow_one] at h
  simp only [cutGates_singleton] at h
  set Q : ℝ := (q : ℝ) ^ 2 with hQ
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  have hQ0 : 0 < Q := by linarith only [hQ4]
  have hl : 0 < Real.log (Q + 1) := Real.log_pos (by linarith only [hQ4])
  set t : ℝ := X.mean fun S => (siteGates v S : ℝ) with ht
  have hJ : Real.exp (-(t * Real.log (Q + 1))) ≤ X.mean fun S => ((Q + 1) ^ siteGates v S)⁻¹ :=
    StrongKDesign.RandomSchedule.exp_neg_mean_mul_log_le X (siteGates v) (by linarith only [hQ4])
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfrac : (Q - 1) / (Q ^ n - 1) ≤ (Q ^ m)⁻¹ := by
    have h1 : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
    have h2 : 1 ≤ Q ^ m := one_le_pow₀ (by linarith only [hQ4])
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [h1]) (by linarith only [h2]), hm, pow_succ]
    nlinarith only [h2]
  have h0 : 0 ≤ (Q - 1) / (Q ^ n - 1) := by
    have h1 : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
    exact div_nonneg (by linarith only [hQ4]) (by linarith only [h1])
  have hchain := hJ.trans h
  have hC : 0 < C := by
    by_contra hC
    exact absurd ((Real.exp_pos _).trans_le hchain) (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) h0))
  have hlog := Real.log_le_log (Real.exp_pos _) (hchain.trans (mul_le_mul_of_nonneg_left hfrac hC.le))
  rw [Real.log_exp, Real.log_mul hC.ne' (inv_ne_zero (pow_ne_zero _ hQ0.ne')), Real.log_inv, Real.log_pow] at hlog
  have hm' : (n : ℝ) - 1 = m := by
    rw [hm]
    push_cast
    ring
  unfold mixedGateBound
  rw [← hQ, hm', div_le_iff₀ hl]
  linarith only [hlog]

end RelativeMixed

/-- **Random circuits** (`MixedRandomBound`). -/
theorem mixedRandomBound : MixedRandomBound := by
  intro n q hq hn X C hrel
  have hsite := mixedGateBound_le_mean hq hn X C hrel
  refine ⟨hsite, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hsite v
  have h2 : (fun S : List (Edge n) => ∑ v, (siteGates v S : ℝ)) = fun S => 2 * (S.length : ℝ) := by
    funext S
    exact_mod_cast sum_siteGates S
  rw [← X.mean_sum, h2, X.mean_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- **Fixed circuits** (`MixedFixedBound`). -/
theorem mixedFixedBound : MixedFixedBound := by
  intro n q L hq hn S C hrel
  rw [← randLaw_fixed] at hrel
  have h := mixedRandomBound n q hq hn _ C hrel
  have hmean : ∀ f : List (Edge n) → ℝ, (RandomSchedule.fixed (List.ofFn S)).mean f = f (List.ofFn S) :=
    fun f => RandomSchedule.mean_eq_const _ fun _ _ => rfl
  simpa only [hmean, List.length_ofFn] using h

namespace RelativeMixed

/-- `(q²+1)^(−t_A)` of a list of `T` gates is a product over the gates. -/
theorem inv_pow_cutGates (x : ℝ) (A : Finset (Fin n)) : ∀ (T : ℕ) (S : Fin T → Edge n),
    (x ^ cutGates A (List.ofFn S))⁻¹ = ∏ i, if ((S i).1.1 ∈ A ↔ (S i).1.2 ∈ A) then 1 else x⁻¹
  | 0, S => by simp [cutGates]
  | T + 1, S => by
    rw [Fin.prod_univ_succ, ← inv_pow_cutGates x A T fun i => S i.succ, List.ofFn_succ]
    unfold cutGates
    rw [List.countP_cons]
    by_cases h : ((S 0).1.1 ∈ A ↔ (S 0).1.2 ∈ A)
    · simp [h]
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte, pow_succ, mul_inv]
      ring

theorem edgeCutWeight_compl (w : Edge n → ℝ) (A : Finset (Fin n)) : edgeCutWeight w Aᶜ = edgeCutWeight w A := by
  unfold edgeCutWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.mem_compl, not_iff_not]

/-- The cut weights of the single sites add up to `2`. -/
theorem sum_edgeCutWeight_singleton (w : Edge n → ℝ) (h1 : ∑ e, w e = 1) : ∑ v, edgeCutWeight w {v} = 2 := by
  unfold edgeCutWeight
  rw [Finset.sum_comm]
  have h : ∀ e : Edge n, (∑ v : Fin n, if (e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n)))
      then 0 else w e) = 2 * w e := by
    intro e
    have h' : ∀ v : Fin n, (if (e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.2 ∈ ({v} : Finset (Fin n))) then 0 else w e) =
        (if e.1.1 = v then w e else 0) + if e.1.2 = v then w e else 0 := by
      intro v
      simp only [Finset.mem_singleton]
      by_cases ha : e.1.1 = v
      · have hb : e.1.2 ≠ v := fun hb => e.2 (ha.trans hb.symm)
        simp [ha, hb]
      · by_cases hb : e.1.2 = v <;> simp [ha, hb]
    simp only [h', Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, two_mul]
  simp only [h, ← Finset.mul_sum, h1, mul_one]

end RelativeMixed

/-- **Independent random edges** (`MixedIidBound`). -/
theorem mixedIidBound : MixedIidBound := by
  intro n q T hq hn w h0 h1 C hrel A hA hAu hmin
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set c := edgeCutWeight w A with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    unfold edgeCutWeight
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    exacts [le_rfl, h0 e]
  -- the least cut weight is at most `2/3`
  have hc23 : c ≤ 2 / 3 := by
    have h : ∑ _v : Fin n, c ≤ ∑ v, edgeCutWeight w {v} := by
      refine Finset.sum_le_sum fun v _ => hmin {v} (Finset.singleton_nonempty v) fun h => ?_
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [sum_edgeCutWeight_singleton w h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 := mul_le_mul_of_nonneg_right h3 hc0
    linarith only [h, h4]
  -- take the smaller side of the cut
  obtain ⟨B, hB, hBu, hBc, hBn⟩ : ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ edgeCutWeight w B = c ∧
      2 * B.card ≤ n := by
    by_cases h : 2 * A.card ≤ n
    · exact ⟨A, hA, hAu, rfl, h⟩
    refine ⟨Aᶜ, ?_, ?_, edgeCutWeight_compl w A, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      exact hAu
    · rw [Ne, Finset.compl_eq_univ_iff]
      exact hA.ne_empty
    · have := A.card_le_univ
      rw [Finset.card_compl]
      simp only [Fintype.card_fin] at this ⊢
      omega
  set Q : ℝ := (q : ℝ) ^ 2 with hQ
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  have hQ0 : 0 < Q := by linarith only [hQ4]
  rw [← randLaw_iidSchedule w h0 h1] at hrel
  have h := mixedCutBound n q hq (iidSchedule w h0 h1 T) C hrel B hB hBu
  rw [← hQ] at h
  set x : ℝ := c * (Q / (Q + 1)) with hx
  have hx0 : 0 ≤ x := mul_nonneg hc0 (div_nonneg hQ0.le (by linarith only [hQ0]))
  have hxc : x ≤ c := by
    have h1 : Q / (Q + 1) ≤ 1 := (div_le_one (by linarith only [hQ0])).mpr (by linarith only)
    exact mul_le_of_le_one_right hc0 h1
  have h1x : 0 < 1 - x := by linarith only [hxc, hc23]
  have hmean : (iidSchedule w h0 h1 T).mean (fun S => ((Q + 1) ^ cutGates B S)⁻¹) = (1 - x) ^ T := by
    have hone : ∑ e : Edge n, w e * (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 1 else (Q + 1)⁻¹) = 1 - x := by
      have h2 : ∀ e : Edge n, w e * (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 1 else (Q + 1)⁻¹) =
          w e - (if (e.1.1 ∈ B ↔ e.1.2 ∈ B) then 0 else w e) * (Q / (Q + 1)) := by
        intro e
        have h3 : Q + 1 ≠ 0 := by positivity
        split_ifs
        · ring
        · field_simp
          ring
      simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
      rw [hx, ← hBc, edgeCutWeight]
    change ∑ S : Fin T → Edge n, schedWeight w S * ((Q + 1) ^ cutGates B (List.ofFn S))⁻¹ = _
    simp only [inv_pow_cutGates, schedWeight, ← Finset.prod_mul_distrib]
    rw [← hone, ← Fin.prod_const, Fintype.prod_sum]
  rw [hmean] at h
  obtain ⟨m, hm⟩ : ∃ m, n = B.card + m := Nat.exists_eq_add_of_le (by omega)
  have h1n : 1 < Q ^ n := one_lt_pow₀ (by linarith only [hQ4]) (by omega)
  have h1b : 1 ≤ Q ^ B.card := one_le_pow₀ (by linarith only [hQ4])
  have hfrac : (Q ^ B.card - 1) / (Q ^ n - 1) ≤ (Q ^ m)⁻¹ := by
    have h1m : 1 ≤ Q ^ m := one_le_pow₀ (by linarith only [hQ4])
    have h2 : Q ^ n = Q ^ B.card * Q ^ m := by rw [← pow_add, ← hm]
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [h1n]) (by linarith only [h1m]), h2]
    nlinarith only [h1m]
  have hf0 : 0 ≤ (Q ^ B.card - 1) / (Q ^ n - 1) := div_nonneg (by linarith only [h1b]) (by linarith only [h1n])
  have hC : 0 < C := by
    by_contra hC
    exact absurd ((pow_pos h1x T).trans_le h) (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) hf0))
  have hlog := Real.log_le_log (pow_pos h1x T) (h.trans (mul_le_mul_of_nonneg_left hfrac hC.le))
  rw [Real.log_pow, Real.log_mul hC.ne' (inv_ne_zero (pow_ne_zero _ hQ0.ne')), Real.log_inv, Real.log_pow] at hlog
  have hlx : -(3 * c) ≤ Real.log (1 - x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1x)
    have h2 : (1 - x)⁻¹ ≤ 1 + 3 * c := by
      rw [inv_le_iff_one_le_mul₀ h1x]
      nlinarith only [hx0, hxc, hc23, hc0]
    linarith only [h2]
  have hT := mul_le_mul_of_nonneg_left hlx (Nat.cast_nonneg (α := ℝ) T)
  have hlQ : Real.log Q = 2 * Real.log q := by
    rw [hQ, Real.log_pow]
    norm_num
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq'])
  have hnm : (n : ℝ) ≤ 2 * m := by exact_mod_cast (show n ≤ 2 * m by omega)
  have hfin := mul_le_mul_of_nonneg_right hnm hlq
  rw [hlQ] at hlog
  linarith only [hlog, hT, hfin]

end StrongKDesign

end
