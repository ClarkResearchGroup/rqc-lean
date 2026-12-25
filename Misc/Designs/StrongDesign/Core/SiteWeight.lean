import Designs.TwoCopies.Criteria.OperatorInfluence
import Designs.TwoCopies.Criteria.MixedLower
import Designs.Model.TwoQueries.LightConeStatement

/-!
# The weight of an operator on single sites

`siteWeight A = ∑ j, ‖E_{all sites except j} A‖²`, where `E_D` (`avgOn D`) replaces the sites of `D` by their
normalized trace. For a traceless `A` this is the squared norm of the part of `A` that acts on one site only.

A layer of disjoint Haar gates keeps at least the fraction `2 / (q² + 1)` of this weight on average, for every
geometry. A Haar unitary on the whole register leaves the fraction `n (q² - 1) / (q^(2n) - 1)` of the squared norm.

Main results:

* `siteWeight_circuit_ge`: `T` layers of disjoint Haar gates keep on average at least `(2 / (q² + 1))^T` of the site
  weight of a traceless operator.
* `integral_siteWeight_haar`: the exact Haar average of the site weight of a traceless operator.
* `exists_siteWeight_eq_hsSq`: a nonzero traceless operator whose whole squared norm is site weight.
* `avgOn_conj_apply`: the entries of `E_D (C† A C)` are linear combinations of the numbers `star (C a b) * C a' b'`,
  with the coefficients `avgCoeff`, which do not depend on `C`.

Tools of independent use: `avgOn_pauli` and `hsSq_avgOn_eq` (the average `E_D` keeps exactly the Pauli strings that
are trivial on `D`), and `hsSq_avgOn_add_le`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

open MixedLower (pc sum_pc_smul hsSq_sum_smul hsSq_pauli trivialOn card_trivialOn)

variable {n q : ℕ}

/-- The weight of `A` on single sites: the sum over the sites `j` of the squared norm of `A` with every site except
`j` replaced by its normalized trace. -/
def siteWeight (A : Matrix (Reg n q) (Reg n q) ℂ) : ℝ := ∑ j : Fin n, hsSq (avgOn {j}ᶜ A)

/-! ## The average in the Pauli basis -/

/-- The average over the sites of `D` keeps a Pauli string that is trivial on `D` and kills every other one. -/
theorem avgOn_pauli [NeZero q] (D : Finset (Fin n)) (s : PString n q) :
    avgOn D (pauli s) = if ∀ v ∈ D, s v = 0 then pauli s else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  ext i j
  let g : Fin n → ℂ := fun k => if k ∈ D then (if s k = 0 then 1 else 0) else weyl q (s k) (i k) (j k)
  have hsum : ∑ z : Reg n q, pauli s (D.piecewise z i) (D.piecewise z j) = (q : ℂ) ^ n * ∏ k, g k := by
    have h1 : ∀ z : Reg n q, pauli s (D.piecewise z i) (D.piecewise z j) =
        ∏ k, (if k ∈ D then weyl q (s k) (z k) (z k) else weyl q (s k) (i k) (j k)) := by
      intro z
      simp only [pauli, Matrix.of_apply]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ D <;> simp [hk]
    have h2 : ∑ z : Reg n q, ∏ k, (if k ∈ D then weyl q (s k) (z k) (z k) else weyl q (s k) (i k) (j k)) =
        ∏ k, ∑ c : Fin q, (if k ∈ D then weyl q (s k) c c else weyl q (s k) (i k) (j k)) :=
      (Fintype.prod_sum fun (k : Fin n) (c : Fin q) =>
        if k ∈ D then weyl q (s k) c c else weyl q (s k) (i k) (j k)).symm
    have h3 : ∀ k, ∑ c : Fin q, (if k ∈ D then weyl q (s k) c c else weyl q (s k) (i k) (j k)) =
        (q : ℂ) * g k := by
      intro k
      by_cases hk : k ∈ D
      · have htr : ∑ c, weyl q (s k) c c = if s k = 0 then (q : ℂ) else 0 := Rqc.trace_weyl (s k)
        simp only [g, hk, ↓reduceIte, htr, mul_ite, mul_one, mul_zero]
      · simp [g, hk]
    simp only [h1]
    rw [h2]
    simp only [h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (Reg n q) : ℂ) = (q : ℂ) ^ n := by simp
  simp only [avgOn, Matrix.of_apply, hsum, hcard]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n hq0)]
  by_cases hD : ∀ v ∈ D, s v = 0
  · rw [ite_eq_left hD]
    by_cases hij : ∀ k ∈ D, i k = j k
    · rw [ite_eq_left hij]
      simp only [pauli, Matrix.of_apply]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ D
      · simp only [g, hk, ↓reduceIte, hD k hk, weyl_zero', hij k hk, Matrix.one_apply_eq]
      · simp only [g, hk, ↓reduceIte]
    · rw [ite_eq_right hij]
      obtain ⟨k, hk⟩ := not_forall.1 hij
      obtain ⟨hkD, hne⟩ := Classical.not_imp.1 hk
      symm
      simp only [pauli, Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [hD k hkD, weyl_zero', Matrix.one_apply_ne hne]
  · rw [ite_eq_right hD]
    obtain ⟨k, hk⟩ := not_forall.1 hD
    obtain ⟨hkD, hne⟩ := Classical.not_imp.1 hk
    have h0 : ∏ k, g k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [g, hkD, hne, ↓reduceIte])
    simp [h0]

private theorem avgOn_sum_smul (D : Finset (Fin n)) (c : PString n q → ℂ) :
    avgOn D (∑ s, c s • pauli s) = ∑ s, c s • avgOn D (pauli s) := by
  ext i j
  simp only [avgOn, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ k ∈ D, i k = j k
  · simp only [ite_eq_left h]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

/-- The squared norm of the average over `D` is the Pauli weight of the strings that are trivial on `D`. -/
theorem hsSq_avgOn_eq [NeZero q] (D : Finset (Fin n)) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    hsSq (avgOn D M) = (q : ℝ) ^ n * ∑ s ∈ trivialOn q D, ‖pc M s‖ ^ 2 := by
  have h : avgOn D M = ∑ s ∈ trivialOn q D, pc M s • pauli s := by
    conv_lhs => rw [← sum_pc_smul M]
    rw [avgOn_sum_smul, trivialOn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [avgOn_pauli]
    split_ifs
    · rfl
    · rw [smul_zero]
  rw [h, hsSq_sum_smul]

private theorem pc_zero_of_trace [NeZero q] {M : Matrix (Reg n q) (Reg n q) ℂ} (hM : M.trace = 0) :
    pc M 0 = 0 := by
  have h : pauli (0 : PString n q) = 1 := Rqc.pauliStr_zero
  rw [pc, h, Matrix.conjTranspose_one, Matrix.one_mul, hM, mul_zero]

/-- For a traceless operator the parts on the site `a` and on the site `b` are orthogonal pieces of the part on
`{a, b}`. -/
theorem hsSq_avgOn_add_le [NeZero q] {a b : Fin n} (hab : a ≠ b) {M : Matrix (Reg n q) (Reg n q) ℂ}
    (hM : M.trace = 0) : hsSq (avgOn {a}ᶜ M) + hsSq (avgOn {b}ᶜ M) ≤ hsSq (avgOn {a, b}ᶜ M) := by
  simp only [hsSq_avgOn_eq]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_union_inter]
  have h0 : ∑ s ∈ trivialOn q {a}ᶜ ∩ trivialOn q {b}ᶜ, ‖pc M s‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [trivialOn, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_singleton] at hs
    have hs0 : s = 0 := by
      funext v
      by_cases hv : v = a
      · exact hs.2 v (hv ▸ hab)
      · exact hs.1 v hv
    rw [hs0, pc_zero_of_trace hM]
    simp
  rw [h0, add_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => by positivity
  intro s hs
  simp only [trivialOn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    Finset.mem_singleton, Finset.mem_insert, not_or] at hs ⊢
  rcases hs with h | h
  · exact fun v hv => h v hv.1
  · exact fun v hv => h v hv.2

/-! ## One layer in the voter picture -/

private theorem ex_eq_of_not_conflict (q : ℕ) (M : List (Edge n)) (D : Finset (Fin n)) (G : Finset (Fin n) → ℝ)
    (h : ∀ e ∈ M, ¬ IsConflict D e) : Coins.ex q M D G = G D := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    have he := h e List.mem_cons_self
    rw [Coins.ex_cons, Coins.step_of_not_conflict he, Coins.step_of_not_conflict he,
      ih fun f hf => h f (List.mem_cons_of_mem _ hf)]
    ring

/-- One layer of disjoint gates in the voter picture, started from the complements of single sites. The function `G`
is nonnegative and satisfies `G {a}ᶜ + G {b}ᶜ ≤ G {a, b}ᶜ`. -/
private theorem layer_sum_le (q : ℕ) (hq : 1 ≤ q) (G : Finset (Fin n) → ℝ) (hG0 : ∀ D, 0 ≤ G D)
    (hG : ∀ a b : Fin n, a ≠ b → G {a}ᶜ + G {b}ᶜ ≤ G {a, b}ᶜ) (M : List (Edge n))
    (hM : M.Pairwise GateDisjoint) (J : Finset (Fin n)) (hJ : ∀ e ∈ M, e.1.1 ∈ J ∧ e.1.2 ∈ J) :
    2 / ((q : ℝ) ^ 2 + 1) * ∑ j ∈ J, G {j}ᶜ ≤ ∑ j ∈ J, Coins.ex q M {j}ᶜ G := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
  have hθ0 : 0 ≤ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hθ1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hθp : 1 - coefP q = 2 / ((q : ℝ) ^ 2 + 1) / 2 := by
    have hne : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
    unfold coefP
    field_simp
    ring
  induction M generalizing J with
  | nil =>
    simp only [Coins.ex_nil]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => hG0 _) hθ1
  | cons e M ih =>
    obtain ⟨hdis, hM'⟩ := List.pairwise_cons.1 hM
    obtain ⟨ha, hb⟩ := hJ e List.mem_cons_self
    have hb' : e.1.2 ∈ J.erase e.1.1 := Finset.mem_erase.2 ⟨e.2.symm, hb⟩
    set J' := (J.erase e.1.1).erase e.1.2 with hJ'
    have hsplit : ∀ F : Fin n → ℝ, ∑ j ∈ J, F j = F e.1.1 + (F e.1.2 + ∑ j ∈ J', F j) := by
      intro F
      rw [← Finset.add_sum_erase J F ha, ← Finset.add_sum_erase (J.erase e.1.1) F hb']
    have ih' := ih hM' J' fun f hf => by
      obtain ⟨h11, h12, h21, h22⟩ := hdis f hf
      obtain ⟨hf1, hf2⟩ := hJ f (List.mem_cons_of_mem _ hf)
      exact ⟨Finset.mem_erase.2 ⟨h21.symm, Finset.mem_erase.2 ⟨h11.symm, hf1⟩⟩,
        Finset.mem_erase.2 ⟨h22.symm, Finset.mem_erase.2 ⟨h12.symm, hf2⟩⟩⟩
    have hrest : ∑ j ∈ J', Coins.ex q (e :: M) {j}ᶜ G = ∑ j ∈ J', Coins.ex q M {j}ᶜ G := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hJ', Finset.mem_erase, Finset.mem_erase] at hj
      have hc : ¬ IsConflict ({j}ᶜ : Finset (Fin n)) e := by
        simp [IsConflict, Ne.symm hj.1, Ne.symm hj.2.1]
      rw [Coins.ex_cons, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc]
      ring
    have hpair : Coins.ex q M ({e.1.1, e.1.2}ᶜ : Finset (Fin n)) G = G {e.1.1, e.1.2}ᶜ := by
      refine ex_eq_of_not_conflict q M _ G fun f hf => ?_
      obtain ⟨h11, h12, h21, h22⟩ := hdis f hf
      simp [IsConflict, h11.symm, h12.symm, h21.symm, h22.symm]
    have hend : ∀ k : Fin n, IsConflict ({k}ᶜ : Finset (Fin n)) e →
        ((({k}ᶜ : Finset (Fin n)).erase e.1.1).erase e.1.2) = {e.1.1, e.1.2}ᶜ →
        2 / ((q : ℝ) ^ 2 + 1) / 2 * G {e.1.1, e.1.2}ᶜ ≤ Coins.ex q (e :: M) {k}ᶜ G := by
      intro k hc her
      rw [Coins.ex_cons, Coins.step_false hc, her, hpair, hθp]
      exact le_add_of_nonneg_left (mul_nonneg (Coins.coefP_nonneg q) (Coins.ex_nonneg q M _ hG0))
    have h1 := hend e.1.1 (Or.inr ⟨by simp, by simpa using e.2.symm⟩) (by
      ext v
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert]
      tauto)
    have h2 := hend e.1.2 (Or.inl ⟨by simpa using e.2, by simp⟩) (by
      ext v
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert]
      tauto)
    have h3 := mul_le_mul_of_nonneg_left (hG e.1.1 e.1.2 e.2) hθ0
    rw [hsplit fun j => G {j}ᶜ, hsplit fun j => Coins.ex q (e :: M) {j}ᶜ G, hrest, mul_add, mul_add]
    rw [mul_add] at h3
    linarith only [h1, h2, h3, ih']

/-! ## Layered circuits -/

private theorem trace_conj_of_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C * Cᴴ = 1)
    {A : Matrix ι ι ℂ} (hA : A.trace = 0) : (Cᴴ * A * C).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hC, Matrix.one_mul, hA]

private theorem continuous_hsSq_avgOn' {α : Type*} [TopologicalSpace α] (D : Finset (Fin n))
    {F : α → Matrix (Reg n q) (Reg n q) ℂ} (hF : Continuous F) : Continuous fun t => hsSq (avgOn D (F t)) := by
  have h : ∀ i j, Continuous fun t => avgOn D (F t) i j := by
    intro i j
    simp only [avgOn, Matrix.of_apply]
    split_ifs
    · exact (continuous_finsetSum _ fun z _ => hF.matrix_elem _ _).div_const _
    · exact continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h i j).norm.pow 2

private theorem integrable_hsSq_avgOn_circuit (A : Matrix (Reg n q) (Reg n q) ℂ) (S : List (Edge n))
    (D : Finset (Fin n)) :
    Integrable (fun g => hsSq (avgOn D ((circuit S.get g)ᴴ * A * circuit S.get g))) (gateMeasure q S.length) :=
  integrable_gate_of_continuous (continuous_hsSq_avgOn' D
    (((continuous_circuit S.get).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      (continuous_circuit S.get)))

private theorem layers_sum_le [NeZero q] (hq : 2 ≤ q) {A : Matrix (Reg n q) (Reg n q) ℂ} (hA : A.trace = 0)
    (layers : List (List (Edge n))) (hpw : ∀ M ∈ layers, M.Pairwise GateDisjoint) :
    (2 / ((q : ℝ) ^ 2 + 1)) ^ layers.length * siteWeight A ≤
      ∑ j, Coins.ex q layers.flatten {j}ᶜ fun D => hsSq (avgOn D A) := by
  induction layers with
  | nil => simp [siteWeight]
  | cons M rest ih =>
    have ih' := ih fun N hN => hpw N (List.mem_cons_of_mem _ hN)
    set G : Finset (Fin n) → ℝ := fun D => Coins.ex q rest.flatten D fun D' => hsSq (avgOn D' A) with hGdef
    have hGint : ∀ D, G D = ∫ g, hsSq (avgOn D ((circuit rest.flatten.get g)ᴴ * A * circuit rest.flatten.get g))
        ∂gateMeasure q rest.flatten.length := fun D => (integral_hsSq_avgOn_circuit hq A rest.flatten D).symm
    have hG0 : ∀ D, 0 ≤ G D := fun D => Coins.ex_nonneg q _ D fun D' =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hG : ∀ a b : Fin n, a ≠ b → G {a}ᶜ + G {b}ᶜ ≤ G {a, b}ᶜ := by
      intro a b hab
      rw [hGint, hGint, hGint, ← integral_add (integrable_hsSq_avgOn_circuit A _ _)
        (integrable_hsSq_avgOn_circuit A _ _)]
      refine integral_mono ((integrable_hsSq_avgOn_circuit A _ _).add (integrable_hsSq_avgOn_circuit A _ _))
        (integrable_hsSq_avgOn_circuit A _ _) fun g => ?_
      exact hsSq_avgOn_add_le hab
        (trace_conj_of_mul (Unitary.mul_star_self_of_mem (circuit_mem_unitary rest.flatten.get g)) hA)
    have hlayer := layer_sum_le q (by omega) G hG0 hG M (hpw M List.mem_cons_self) Finset.univ
      fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have happ : ∀ j : Fin n, Coins.ex q (M :: rest).flatten {j}ᶜ (fun D => hsSq (avgOn D A)) =
        Coins.ex q M {j}ᶜ G := by
      intro j
      rw [List.flatten_cons, Coins.ex_append]
    simp only [happ]
    refine le_trans ?_ hlayer
    rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih' (by positivity)

/-- **Layers keep weight on single sites.** `T` layers of disjoint two-site Haar gates keep on average at least the
fraction `(2 / (q² + 1))^T` of the site weight of a traceless operator, for every geometry. -/
theorem siteWeight_circuit_ge (hq : 2 ≤ q) {T : ℕ} (S : List (Edge n)) (hS : IsLayered S.get T)
    {A : Matrix (Reg n q) (Reg n q) ℂ} (hA : A.trace = 0) :
    (2 / ((q : ℝ) ^ 2 + 1)) ^ T * siteWeight A ≤
      ∫ g, siteWeight ((circuit S.get g)ᴴ * A * circuit S.get g) ∂gateMeasure q S.length := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨layers, hlen, hpw, hfl⟩ := hS
  rw [List.ofFn_get] at hfl
  subst hlen
  have hint : ∫ g, siteWeight ((circuit S.get g)ᴴ * A * circuit S.get g) ∂gateMeasure q S.length =
      ∑ j, Coins.ex q S {j}ᶜ fun D => hsSq (avgOn D A) := by
    unfold siteWeight
    rw [integral_finsetSum _ fun j _ => integrable_hsSq_avgOn_circuit A S _]
    exact Finset.sum_congr rfl fun j _ => integral_hsSq_avgOn_circuit hq A S _
  rw [hint, hfl]
  exact layers_sum_le hq hA layers hpw

/-! ## The Haar average -/

section Haar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_mul_eq (X Y : Matrix ι ι ℂ) : (X * Y).trace = ∑ i, ∑ j, X i j * Y j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Two-copy twirl summed against a weight. -/
private theorem sum_twirl_mul (x y : ℂ) (f : ι × ι → ι × ι → ℂ) :
    ∑ p : ι × ι, ∑ r : ι × ι, (x • 1 + y • Rqc.swapOp : Matrix (ι × ι) (ι × ι) ℂ) p r * f p r =
      x * ∑ p, f p p + y * ∑ p : ι × ι, f p (p.2, p.1) := by
  have h : ∀ p : ι × ι, ∑ r : ι × ι, (x • 1 + y • Rqc.swapOp : Matrix (ι × ι) (ι × ι) ℂ) p r * f p r =
      x * f p p + y * f p (p.2, p.1) := by
    intro p
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    · simp [Matrix.one_apply]
    · rw [Finset.sum_eq_single (p.2, p.1)]
      · simp [Rqc.swapOp]
      · intro r _ hr
        have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := fun h' => hr (Prod.ext h'.2.symm h'.1.symm)
        simp [Rqc.swapOp, hne]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- `E |tr (P† U† M U)|² = ‖P‖² ‖M‖² / (d² - 1)` for traceless `P` and `M` in dimension `d`. -/
private theorem integral_normSq_trace (hd : 2 ≤ Fintype.card ι) {M P : Matrix ι ι ℂ} (hM : M.trace = 0)
    (hP : P.trace = 0) :
    ∫ U : UG ι, ‖(Pᴴ * ((U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ))).trace‖ ^ 2 ∂haar ι =
      (∑ i, ∑ j, ‖P i j‖ ^ 2) * (∑ i, ∑ j, ‖M i j‖ ^ 2) / ((Fintype.card ι : ℝ) ^ 2 - 1) := by
  let f : ι × ι → ι × ι → ℂ := fun p r => M r.1 p.1 * star (M p.2 r.2)
  have hpt : ∀ U : UG ι, ((‖(Pᴴ * ((U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ))).trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : ι × ι, ∑ r : ι × ι, (Rqc.cjι U Pᴴ ⊗ₖ Rqc.cjι U P) p r * f p r := by
    intro U
    have h1 : (Pᴴ * ((U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ))).trace =
        ∑ i, ∑ j, Rqc.cjι U Pᴴ i j * M j i := by
      rw [← trace_mul_eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Rqc.cjι, Matrix.mul_assoc]
    have hst : ∀ i j, star (Rqc.cjι U Pᴴ i j) = Rqc.cjι U P j i := by
      intro i j
      have h : (Rqc.cjι U Pᴴ)ᴴ = Rqc.cjι U P := by
        simp only [Rqc.cjι, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← h, conjTranspose_apply]
    have h2 : star ((Pᴴ * ((U : Matrix ι ι ℂ)ᴴ * M * (U : Matrix ι ι ℂ))).trace) =
        ∑ k, ∑ l, Rqc.cjι U P k l * star (M k l) := by
      rw [h1]
      simp only [star_sum, star_mul', hst]
      exact Finset.sum_comm
    push_cast
    rw [← Complex.mul_conj', ← Complex.star_def, h2, h1, Finset.sum_mul_sum]
    simp only [Finset.sum_mul_sum, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, f]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hint : ∀ p r, Integrable (fun U : UG ι => (Rqc.cjι U Pᴴ ⊗ₖ Rqc.cjι U P) p r * f p r) (haar ι) :=
    fun p r => integrable_haar_of_continuous (((Rqc.continuous_kron Pᴴ P).matrix_elem p r).mul continuous_const)
  have htw : ∀ p r, ∫ U : UG ι, (Rqc.cjι U Pᴴ ⊗ₖ Rqc.cjι U P) p r * f p r ∂haar ι =
      Rqc.twirl2gι ι Pᴴ P p r * f p r := by
    intro p r
    rw [integral_mul_const]
    rfl
  have hone : ∑ p, f p p = 0 := by
    simp only [f, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum]
    have h : ∑ i, M i i = 0 := hM
    rw [h, zero_mul]
  have hns : ∀ X : Matrix ι ι ℂ, ∑ i, ∑ j, X i j * star (X i j) = ((∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ) : ℂ) := by
    intro X
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have hswap : ∑ p : ι × ι, f p (p.2, p.1) = ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hns M]
    simp only [f, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hPP : (Pᴴ * P).trace = ((∑ i, ∑ j, ‖P i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hns P, trace_mul_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, mul_comm]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hpt]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun r _ => hint p r]
  have hinner : ∀ p, ∫ U : UG ι, ∑ r : ι × ι, (Rqc.cjι U Pᴴ ⊗ₖ Rqc.cjι U P) p r * f p r ∂haar ι =
      ∑ r : ι × ι, Rqc.twirl2gι ι Pᴴ P p r * f p r := by
    intro p
    rw [integral_finsetSum _ fun r _ => hint p r]
    exact Finset.sum_congr rfl fun r _ => htw p r
  simp only [hinner, Rqc.twirl2gι_eq Pᴴ P hd]
  rw [sum_twirl_mul, hone, hswap, hP, hPP]
  have hd0 : (Fintype.card ι : ℂ) ≠ 0 := Rqc.natCast_ne_zero_of_two_le hd
  have hd1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := Rqc.natCast_sq_sub_one_ne_zero hd
  simp only [mul_zero, sub_zero, zero_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one]
  field_simp

end Haar

private theorem integral_pc_haar [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {A : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : A.trace = 0) {s : PString n q} (hs : s ≠ 0) :
    ∫ U : UG (Reg n q), ‖pc ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ)) s‖ ^ 2
        ∂haar (Reg n q) = hsSq A / ((q : ℝ) ^ n * ((q : ℝ) ^ (2 * n) - 1)) := by
  have hcard : Fintype.card (Reg n q) = q ^ n := by simp
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [hcard]
    exact Nat.one_lt_pow (by omega) (by omega)
  have hP : (pauli s).trace = 0 := by
    have h : (pauli s).trace = if s = 0 then (q : ℂ) ^ n else 0 := Rqc.trace_pauliStr s
    rw [h, ite_eq_right hs]
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
  have h := integral_normSq_trace hd hA hP
  have hp : ∑ i, ∑ j, ‖pauli s i j‖ ^ 2 = (q : ℝ) ^ n := hsSq_pauli s
  have hA' : ∑ i, ∑ j, ‖A i j‖ ^ 2 = hsSq A := rfl
  rw [hp, hA', hcard, Nat.cast_pow, ← pow_mul, mul_comm n 2] at h
  have hpt : ∀ M : Matrix (Reg n q) (Reg n q) ℂ,
      ‖pc M s‖ ^ 2 = (((q : ℝ) ^ n) ^ 2)⁻¹ * ‖((pauli s)ᴴ * M).trace‖ ^ 2 := by
    intro M
    rw [pc, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow]
  simp only [hpt]
  rw [integral_const_mul, h, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

/-- **Haar average of the site weight.** For a traceless operator `A` the site weight of `U† A U` is on average
`n (q² - 1) / (q^(2n) - 1)` times the squared norm of `A`. -/
theorem integral_siteWeight_haar (hq : 2 ≤ q) (hn : 1 ≤ n) {A : Matrix (Reg n q) (Reg n q) ℂ}
    (hA : A.trace = 0) :
    ∫ U : UG (Reg n q), siteWeight ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ))
        ∂haar (Reg n q) = n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1) * hsSq A := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))
  have hcont : Continuous fun U : UG (Reg n q) =>
      (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ) :=
    (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_subtype_val
  have hint : ∀ s : PString n q, Integrable (fun U : UG (Reg n q) =>
      ‖pc ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ)) s‖ ^ 2)
      (haar (Reg n q)) := by
    intro s
    refine integrable_haar_of_continuous (Continuous.pow (Continuous.norm ?_) 2)
    unfold pc
    exact continuous_const.mul (continuous_const.matrix_mul hcont).matrix_trace
  have hj : ∀ j : Fin n, ∫ U : UG (Reg n q),
      hsSq (avgOn {j}ᶜ ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ)))
        ∂haar (Reg n q) = ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1) * hsSq A := by
    intro j
    have h0 : (0 : PString n q) ∈ trivialOn q ({j}ᶜ : Finset (Fin n)) := by simp [trivialOn]
    have hc : (((trivialOn q ({j}ᶜ : Finset (Fin n))).erase 0).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
      have he : n - (n - 1) = 1 := by omega
      rw [Finset.card_erase_of_mem h0, card_trivialOn, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
        he, pow_one, Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul, Nat.cast_one, sq]
    have hpt : ∀ U : UG (Reg n q),
        hsSq (avgOn {j}ᶜ ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ))) =
          (q : ℝ) ^ n * ∑ s ∈ (trivialOn q ({j}ᶜ : Finset (Fin n))).erase 0,
            ‖pc ((U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * A * (U : Matrix (Reg n q) (Reg n q) ℂ)) s‖ ^ 2 := by
      intro U
      have htr := trace_conj_of_mul (Unitary.mul_star_self_of_mem U.2) hA
      rw [hsSq_avgOn_eq, Finset.sum_erase]
      rw [pc_zero_of_trace htr]
      simp
    simp only [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => hint s,
      Finset.sum_congr rfl fun s hs => integral_pc_haar hq hn hA (Finset.ne_of_mem_erase hs),
      Finset.sum_const, nsmul_eq_mul, hc, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    field_simp
  unfold siteWeight
  rw [integral_finsetSum _ fun j _ => integrable_haar_of_continuous (continuous_hsSq_avgOn' _ hcont)]
  simp only [hj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## An operator on one site -/

/-- There is a nonzero traceless operator whose whole squared norm is site weight: a one-site shift operator. -/
theorem exists_siteWeight_eq_hsSq (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∃ A : Matrix (Reg n q) (Reg n q) ℂ, A.trace = 0 ∧ 0 < hsSq A ∧ siteWeight A = hsSq A := by
  have : NeZero q := ⟨by omega⟩
  let u : Fin n := ⟨0, hn⟩
  obtain ⟨l₀, hl0⟩ : ∃ l : Fin q × Fin q, l ≠ 0 := by
    refine ⟨(⟨1, hq⟩, 0), fun h => ?_⟩
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp at this
  let s₀ : PString n q := Function.update 0 u l₀
  have hsu : s₀ u = l₀ := Function.update_self _ _ _
  have hs0 : s₀ ≠ 0 := fun h => hl0 (by rw [← hsu, h]; rfl)
  refine ⟨pauli s₀, ?_, ?_, ?_⟩
  · have h : (pauli s₀).trace = if s₀ = 0 then (q : ℂ) ^ n else 0 := Rqc.trace_pauliStr s₀
    rw [h, ite_eq_right hs0]
  · rw [hsSq_pauli]
    exact pow_pos (Nat.cast_pos.2 (by omega)) n
  · unfold siteWeight
    rw [Finset.sum_eq_single u]
    · rw [avgOn_pauli, ite_eq_left]
      intro v hv
      have hvu : v ≠ u := by simpa using hv
      exact Function.update_of_ne hvu _ _
    · intro j _ hj
      rw [avgOn_pauli, ite_eq_right]
      · simp [hsSq]
      · intro h
        exact hl0 (by rw [← hsu]; exact h u (by simpa using Ne.symm hj))
    · intro h
      exact absurd (Finset.mem_univ u) h

/-! ## The entries of the average as linear combinations -/

/-- The coefficient of `star (C a b) * C a' b'` in the entry `(x, y)` of `avgOn D (Cᴴ * A * C)`. -/
def avgCoeff (D : Finset (Fin n)) (A : Matrix (Reg n q) (Reg n q) ℂ) (x y a b a' b' : Reg n q) : ℂ :=
  if ∀ k ∈ D, x k = y k then
    ∑ z : Reg n q, if b = D.piecewise z x ∧ b' = D.piecewise z y then A a a' / (Fintype.card (Reg n q) : ℂ) else 0
  else 0

private theorem conj_apply_div (A C : Matrix (Reg n q) (Reg n q) ℂ) (N : ℂ) (u v : Reg n q) :
    (Cᴴ * A * C) u v / N =
      ∑ a, ∑ b, ∑ a', ∑ b', (if b = u ∧ b' = v then A a a' / N else 0) * (star (C a b) * C a' b') := by
  have h : ∀ a, ∑ b, ∑ a', ∑ b', (if b = u ∧ b' = v then A a a' / N else 0) * (star (C a b) * C a' b') =
      ∑ a', star (C a u) * A a a' * C a' v / N := by
    intro a
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single v]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
        ring
      · intro b' _ hb'
        rw [ite_eq_right fun h => hb' h.2, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ v) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
      rw [ite_eq_right fun h => hb h.1, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ u) h
  simp only [h]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_comm

/-- Every entry of `avgOn D (Cᴴ * A * C)`, for instance with `D = {j}ᶜ`, is a linear combination of the numbers
`star (C a b) * C a' b'` with coefficients that do not depend on `C`. -/
theorem avgOn_conj_apply (D : Finset (Fin n)) (A C : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    avgOn D (Cᴴ * A * C) x y =
      ∑ a, ∑ b, ∑ a', ∑ b', avgCoeff D A x y a b a' b' * (star (C a b) * C a' b') := by
  by_cases h : ∀ k ∈ D, x k = y k
  · simp only [avgOn, avgCoeff, Matrix.of_apply, ite_eq_left h]
    rw [Finset.sum_div]
    simp only [conj_apply_div, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a' _ => ?_)
    exact Finset.sum_comm
  · simp only [avgOn, avgCoeff, Matrix.of_apply, ite_eq_right h, zero_mul, Finset.sum_const_zero]

end StrongDesign

end
