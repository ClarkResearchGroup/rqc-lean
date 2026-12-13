import BlockEquilibration.RandomEdge.Statement
import StrongDesign.RandomEdge.Annealed
import StrongDesign.BridgeBE

/-!
# Same-type experiments against gates on independently sampled edges

Let `w` be a probability vector on the edges, `P̄ = ∑_e w_e P_e` the averaged sign-chain kernel of
`BlockEquilibration` (`avgKernel`, with `w` moved to gates by `gateW`), and `π_s` the sector weights. If
`P̄^T(σ, τ) ≤ (1 + δ) π_s(τ)` whenever `σ, τ` have the same parity, then every experiment with two forward or two
backward queries has advantage at most `δ + ∑_v (1 − w(∂{v}))^T` against the i.i.d. ensemble of `T` gates.

Only this upper bound on the kernel is used. For a schedule touching every site the second moment of its circuit is
the measure-and-prepare map of its kernel (`BlockEquilibration.circuitMoment_eq`), so the weighted sum of these second
moments lies below `(1 + δ)` times the Haar moment in the completely positive order; the schedules that leave a site
untouched have total weight at most `∑_v (1 − w(∂{v}))^T` and acceptance at most `1`. The lower bound on the advantage
follows by applying the upper one to the complementary outcome `1 − E`.

## Main results

* `outMap`: the average output state as a real-linear function of the Choi matrix;
* `sum_accept_le_of_posSemidef`: `c J_H − ∑_S w_S J_S ≥ 0` gives `∑_S w_S a_S ≤ c a_H` for every experiment;
* `sum_schedWeight_schedKernel`: `∑_S w_S P_{toGateList S} = P̄^T`;
* `sum_untouched_le`: the schedules that leave a site untouched weigh at most `∑_v (1 − w(∂{v}))^T`;
* `annAdvantage_same_le`: the advantage bound for queries of the same type.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The output as a linear function of the Choi matrix -/

section OutMap

theorem Pm_add {K T : Type*} (fw : Bool) (κ : T → K) (J J' : Matrix K K ℂ) :
    Pm fw κ (J + J') = Pm fw κ J + Pm fw κ J' := by
  unfold Pm; cases fw <;> ext i j <;> simp

theorem Pm_real_smul {K T : Type*} (fw : Bool) (κ : T → K) (r : ℝ) (J : Matrix K K ℂ) :
    Pm fw κ (r • J) = ((r : ℝ) : ℂ) • Pm fw κ J := by
  unfold Pm; cases fw <;> ext i j <;> simp [Complex.real_smul, Complex.conj_ofReal]

variable {B K T : Type*} [Fintype B] [Fintype K] [Fintype T]

theorem Phi_add (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (P P' : Matrix T T ℂ) :
    Phi N ρ (P + P') = Phi N ρ P + Phi N ρ P' := by
  simp [Phi, add_smul, Finset.sum_add_distrib]

/-- `J ↦ Phi N ρ (Pm fw κ J)`, real-linear in `J`. -/
def outMap (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (fw : Bool) (κ : T → K) :
    Matrix K K ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun J := Phi N ρ (Pm fw κ J)
  map_add' J J' := by rw [Pm_add, Phi_add]
  map_smul' r J := by
    rw [Pm_real_smul, Phi_smul, RingHom.id_apply, Complex.coe_smul]

theorem outMap_posSemidef (N : T → Matrix B B ℂ) {ρ : Matrix B B ℂ} (hρ : ρ.PosSemidef) (fw : Bool) (κ : T → K)
    {J : Matrix K K ℂ} (hJ : J.PosSemidef) : (outMap N ρ fw κ J).PosSemidef :=
  Phi_posSemidef N hρ (Pm_posSemidef fw κ hJ)

end OutMap

/-! ## From the Choi matrices to the acceptance probabilities -/

/-- The Choi matrix of the circuit ensemble of `S`. -/
abbrev choiS {L : ℕ} (S : Fin L → Edge n) :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂gateMeasure q L

/-- The Choi matrix of the Haar ensemble. -/
abbrev choiH :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

section Accept

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem continuous_accept (Q₁ Q₂ : Query) (x : Experiment n q α) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => accept Q₁ Q₂ x (Ψ g) := by
  unfold accept
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul
    (continuous_matrix fun i j => continuous_output_entry Q₁ Q₂ x hΨ i j)).matrix_trace)

/-- If `c J_H − ∑_{S ∈ s} w_S J_S` is positive semidefinite, then `∑_{S ∈ s} w_S a_S ≤ c a_H` for every experiment
with queries of the same type. -/
theorem sum_accept_le_of_posSemidef {L : ℕ} (Q₁ Q₂ : Query) (hQ : Q₂.forward = Q₁.forward)
    (x : Experiment n q α) (s : Finset (Fin L → Edge n)) (w : (Fin L → Edge n) → ℝ) (c : ℝ)
    (h : (c • choiH (n := n) (q := q) - ∑ S ∈ s, w S • choiS (q := q) S).PosSemidef) :
    ∑ S ∈ s, w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L ≤
      c * ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  set Lm := outMap (Nfam x.V) x.ρ Q₁.forward (kap (n := n) (q := q) Q₁ Q₂) with hLm
  have fS : ∀ S : Fin L → Edge n, ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L =
      (x.E * Lm (choiS (q := q) S)).trace.re := by
    intro S
    have eS := avg_output (gateMeasure q L) Q₁ Q₂ hQ x (continuous_circuit (q := q) S)
    have := integral_re_trace_mul (gateMeasure q L) x.E _ fun i j =>
      integrable_gate_of_continuous (continuous_output_entry Q₁ Q₂ x (continuous_circuit S) i j)
    rw [eS] at this
    exact this
  have fH : ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      (x.E * Lm (choiH (n := n) (q := q))).trace.re := by
    have eH := avg_output (haar (Reg n q)) Q₁ Q₂ hQ x
      (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val
    have := integral_re_trace_mul (haar (Reg n q)) x.E _ fun i j =>
      integrable_haar_of_continuous (continuous_output_entry Q₁ Q₂ x
        (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val i j)
    rw [eH] at this
    exact this
  have hP := re_trace_mul_nonneg x.E_psd (outMap_posSemidef (Nfam x.V) x.ρ_psd Q₁.forward
    (kap (n := n) (q := q) Q₁ Q₂) h)
  rw [← hLm, map_sub, map_smul, map_sum] at hP
  simp only [map_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_sum, Complex.sub_re, Complex.re_sum, Complex.smul_re, smul_eq_mul] at hP
  simp_rw [fS, fH]
  linarith

/-- The experiment with the complementary outcome `1 − E`. -/
def Experiment.compl (x : Experiment n q α) : Experiment n q α where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  V := x.V
  V_unitary := x.V_unitary
  E := 1 - x.E
  E_psd := x.E_le_one
  E_le_one := by simpa using x.E_psd

theorem accept_compl (Q₁ Q₂ : Query) (x : Experiment n q α) {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    accept Q₁ Q₂ x.compl U = 1 - accept Q₁ Q₂ x U := by
  have ho : output Q₁ Q₂ x.compl U = output Q₁ Q₂ x U := rfl
  have ht := output_trace Q₁ Q₂ x hU
  unfold accept
  rw [ho]
  change ((1 - x.E) * output Q₁ Q₂ x U).trace.re = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht, Complex.sub_re, Complex.one_re]

theorem integral_accept_compl_circuit (Q₁ Q₂ : Query) (x : Experiment n q α) {L : ℕ} (S : Fin L → Edge n) :
    ∫ g, accept Q₁ Q₂ x.compl (circuit S g) ∂gateMeasure q L =
      1 - ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L := by
  simp_rw [accept_compl Q₁ Q₂ x (circuit_mem_unitary S _)]
  rw [integral_sub (integrable_const 1)
    (integrable_gate_of_continuous (continuous_accept Q₁ Q₂ x (continuous_circuit S)))]
  simp

theorem integral_accept_compl_haar (Q₁ Q₂ : Query) (x : Experiment n q α) :
    ∫ U : UG (Reg n q), accept Q₁ Q₂ x.compl (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      1 - ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  simp_rw [accept_compl Q₁ Q₂ x (Subtype.prop _)]
  rw [integral_sub (integrable_const 1) (integrable_haar_of_continuous (continuous_accept Q₁ Q₂ x
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val))]
  simp

theorem integral_accept_circuit_mem (Q₁ Q₂ : Query) (x : Experiment n q α) {L : ℕ} (S : Fin L → Edge n) :
    0 ≤ ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L ∧
      ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L ≤ 1 := by
  have h1 := integral_accept_compl_circuit Q₁ Q₂ x S
  have h0 : ∀ y : Experiment n q α, 0 ≤ ∫ g, accept Q₁ Q₂ y (circuit S g) ∂gateMeasure q L :=
    fun y => integral_nonneg fun g => accept_nonneg Q₁ Q₂ y _
  have := h0 x.compl
  exact ⟨h0 x, by linarith⟩

theorem integral_accept_haar_mem (Q₁ Q₂ : Query) (x : Experiment n q α) :
    0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ∧
      ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ≤ 1 := by
  have h1 := integral_accept_compl_haar Q₁ Q₂ x
  have h0 : ∀ y : Experiment n q α,
      0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
    fun y => integral_nonneg fun U => accept_nonneg Q₁ Q₂ y _
  have := h0 x.compl
  exact ⟨h0 x, by linarith⟩

end Accept

/-! ## The Choi matrices through the sign chain -/

theorem mp_sub_sum {R ι : Type} [Fintype R] [DecidableEq R]
    (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) (c : ℝ)
    (u : BlockEquilibration.Config n → BlockEquilibration.Config n → ℝ) (s : Finset ι) (a : ι → ℝ)
    (v : ι → Matrix (BlockEquilibration.Config n) (BlockEquilibration.Config n) ℝ) :
    c • BlockEquilibration.mp X u - ∑ i ∈ s, a i • BlockEquilibration.mp X (v i) =
      BlockEquilibration.mp X fun σ τ => c * u σ τ - ∑ i ∈ s, a i * v i σ τ := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, BlockEquilibration.mp, Matrix.of_apply,
    smul_eq_mul, Complex.real_smul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => by ring

/-- A schedule touching every site gives a gate list that touches every site. -/
theorem cover_toGateList {L : ℕ} {S : Fin L → Edge n} (h : EveryTouched S) (k : Fin n) :
    ∃ e ∈ toGateList S, k = e.fst ∨ k = e.snd := by
  obtain ⟨i, hi⟩ := h k
  refine ⟨toGate (S i), ?_, ?_⟩
  · simp only [toGateList, List.mem_reverse, List.mem_ofFn]
    exact ⟨i, rfl⟩
  · rcases hi with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Kernel bound to Choi bound: if `∑_{S ∈ s} w_S P_S ≤ c π_s` entrywise on the sectors (`sectorKernel`), for
schedules touching every site, then `c J_H − ∑_{S ∈ s} w_S J_S ≥ 0`. -/
theorem choi_posSemidef_of_kernel (hn : 2 ≤ n) (hq : 2 ≤ q) {L : ℕ} (s : Finset (Fin L → Edge n))
    (hs : ∀ S ∈ s, EveryTouched S) (w : (Fin L → Edge n) → ℝ) (c : ℝ)
    (hK : ∀ σ τ, ∑ S ∈ s, w S * BlockEquilibration.schedKernel (q : ℝ) (toGateList S) σ τ ≤
      c * BlockEquilibration.sectorKernel (q : ℝ) σ τ) :
    (c • choiH (n := n) (q := q) - ∑ S ∈ s, w S • choiS (q := q) S).PosSemidef := by
  have e1 : choiH (n := n) (q := q) =
      BlockEquilibration.mp Xchoi (BlockEquilibration.sectorKernel (n := n) (q : ℝ)) := by
    unfold choiH
    rw [← haarMoment_Xchoi, BlockEquilibration.haarMoment_eq (by omega) hq]
  have e2 : ∑ S ∈ s, w S • choiS (q := q) S =
      ∑ S ∈ s, w S • BlockEquilibration.mp Xchoi (BlockEquilibration.schedKernel (q : ℝ) (toGateList S)) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    unfold choiS
    rw [← circuitMoment_Xchoi, BlockEquilibration.circuitMoment_eq hq (cover_toGateList (hs S hS))]
  rw [e1, e2, mp_sub_sum]
  exact BlockEquilibration.posSemidef_measurePrepare hq _ (fun σ τ => by linarith [hK σ τ]) Xchoi_posSemidef

/-! ## Expansion over the schedules -/

/-- An edge as a gate is an equivalence. -/
def toGateEquiv : Edge n ≃ BlockEquilibration.Gate n where
  toFun := toGate
  invFun g := ⟨(g.fst, g.snd), g.ne⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The weights `w` moved to the gates of `BlockEquilibration`. -/
def gateW (w : Edge n → ℝ) : BlockEquilibration.Gate n → ℝ := fun g => w (toGateEquiv.symm g)

theorem avgKernel_gateW (r : ℝ) (w : Edge n → ℝ) :
    BlockEquilibration.avgKernel r (gateW w) = ∑ e, w e • BlockEquilibration.gateKernel r (toGate e) := by
  unfold BlockEquilibration.avgKernel
  exact (Fintype.sum_equiv toGateEquiv _ _ fun e => rfl).symm

theorem cutWeight_gateW (w : Edge n → ℝ) (A : Finset (Fin n)) :
    BlockEquilibration.cutWeight (gateW w) A = cutW w A := by
  unfold BlockEquilibration.cutWeight cutW
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv toGateEquiv _ _ fun e => ?_).symm
  simp only [gateW, Equiv.symm_apply_apply]
  change _ = if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e
  unfold IsConflict
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> simp [h1, h2]

/-- `∑_S w_S P_{toGateList S} = P̄^T`. -/
theorem sum_schedWeight_schedKernel (r : ℝ) (w : Edge n → ℝ) (T : ℕ) :
    ∑ S : Fin T → Edge n, schedWeight w S • BlockEquilibration.schedKernel r (toGateList S) =
      BlockEquilibration.avgKernel r (gateW w) ^ T := by
  induction T with
  | zero => simp [schedWeight, BlockEquilibration.schedKernel, toGateList]
  | succ T ih =>
    rw [pow_succ, ← ih, avgKernel_gateW, Finset.sum_mul_sum, Finset.sum_comm]
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => ?_
    have hk : BlockEquilibration.schedKernel r (toGateList (Fin.cons e S : Fin (T + 1) → Edge n)) =
        BlockEquilibration.schedKernel r (toGateList S) * BlockEquilibration.gateKernel r (toGate e) := by
      simp [BlockEquilibration.schedKernel, toGateList, List.ofFn_succ]
    have hc : (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S) = Fin.cons e S := rfl
    rw [hc, hk, schedWeight_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem gateKernel_nonneg {r : ℝ} (hr : 1 < r) (e : BlockEquilibration.Gate n) (x y : BlockEquilibration.Config n) :
    0 ≤ BlockEquilibration.gateKernel r e x y := by
  have h1 := BlockEquilibration.piWeight_pos hr x
  have h2 := BlockEquilibration.piWeight_pos hr (e.flip x)
  unfold BlockEquilibration.gateKernel
  split_ifs <;> positivity

theorem schedKernel_nonneg {r : ℝ} (hr : 1 < r) (S : List (BlockEquilibration.Gate n))
    (x y : BlockEquilibration.Config n) : 0 ≤ BlockEquilibration.schedKernel r S x y := by
  induction S generalizing x with
  | nil =>
    simp only [BlockEquilibration.schedKernel, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons e S ih =>
    have hk : BlockEquilibration.schedKernel r (e :: S) =
        BlockEquilibration.gateKernel r e * BlockEquilibration.schedKernel r S := by
      simp [BlockEquilibration.schedKernel]
    rw [hk, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (gateKernel_nonneg hr e x z) (ih z)

/-! ## Schedules that leave a site untouched -/

theorem isConflict_singleton {v : Fin n} {e : Edge n} : IsConflict {v} e ↔ e.1.1 = v ∨ e.1.2 = v := by
  have := e.2
  unfold IsConflict
  simp only [Finset.mem_singleton]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h' => this (h.trans h'.symm)⟩
    · exact Or.inr ⟨fun h' => this (h'.trans h.symm), h⟩

theorem sum_offSite (w : Edge n → ℝ) (hw1 : ∑ e, w e = 1) (v : Fin n) :
    ∑ e, (if IsConflict {v} e then 0 else w e) = 1 - cutW w {v} := by
  unfold cutW
  rw [Finset.sum_filter, ← hw1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

instance {L : ℕ} (S : Fin L → Edge n) : Decidable (EveryTouched S) := by unfold EveryTouched; infer_instance

/-- The schedules that leave some site untouched weigh at most `∑_v (1 − w(∂{v}))^T`. -/
theorem sum_untouched_le (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ¬ EveryTouched S), schedWeight w S ≤
      ∑ v : Fin n, (1 - cutW w {v}) ^ T := by
  set f : Fin n → Edge n → ℝ := fun v e => if IsConflict {v} e then 0 else w e with hf
  have hf0 : ∀ v e, 0 ≤ f v e := fun v e => by simp only [hf]; split_ifs <;> simp [hw]
  have hS : ∀ S : Fin T → Edge n, ¬ EveryTouched S → schedWeight w S ≤ ∑ v, ∏ t, f v (S t) := by
    intro S hS
    unfold EveryTouched at hS
    push Not at hS
    obtain ⟨v, hv⟩ := hS
    have he : schedWeight w S = ∏ t, f v (S t) := by
      unfold schedWeight
      refine Finset.prod_congr rfl fun t _ => ?_
      have : ¬ IsConflict {v} (S t) := by
        rw [isConflict_singleton]
        exact fun h => h.elim (hv t).1 (hv t).2
      simp [hf, this]
    rw [he]
    exact Finset.single_le_sum (f := fun v => ∏ t, f v (S t))
      (fun v _ => Finset.prod_nonneg fun t _ => hf0 v _) (Finset.mem_univ v)
  have hsum : ∀ v, ∑ S : Fin T → Edge n, ∏ t, f v (S t) = (1 - cutW w {v}) ^ T := by
    intro v
    have := Finset.prod_univ_sum (fun (_ : Fin T) => (Finset.univ : Finset (Edge n))) (fun _ e => f v e)
    rw [Fintype.piFinset_univ] at this
    rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sum_offSite w hw1 v]
  calc ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ¬ EveryTouched S), schedWeight w S
      ≤ ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ¬ EveryTouched S), ∑ v, ∏ t, f v (S t) :=
        Finset.sum_le_sum fun S hS'' => hS S (Finset.mem_filter.1 hS'').2
    _ ≤ ∑ S : Fin T → Edge n, ∑ v, ∏ t, f v (S t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun S _ _ => Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun t _ => hf0 v _
    _ = ∑ v : Fin n, (1 - cutW w {v}) ^ T := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => hsum v

/-! ## Same-type advantage -/

/-- **Same types.** If `P̄^T(σ, τ) ≤ (1 + δ) π_s(τ)` whenever `σ, τ` have the same parity, and
`∑_v (1 − w(∂{v}))^T ≤ p`, then every experiment with two forward or two backward queries has advantage at most
`δ + p` against the i.i.d. ensemble of `T` gates. -/
theorem annAdvantage_same_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) {δ p : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
      (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
        (1 + δ) * BlockEquilibration.sectorWeight (q : ℝ) τ)
    (hp : ∑ v : Fin n, (1 - cutW w {v}) ^ T ≤ p) (Q₁ Q₂ : Query) (hQ : Q₁.forward = Q₂.forward)
    {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x ≤ δ + p := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  set G := univ.filter (fun S : Fin T → Edge n => EveryTouched S) with hG
  set Bd := univ.filter (fun S : Fin T → Edge n => ¬ EveryTouched S) with hB
  have hKG : ∀ σ τ, ∑ S ∈ G, schedWeight w S * BlockEquilibration.schedKernel (q : ℝ) (toGateList S) σ τ ≤
      (1 + δ) * BlockEquilibration.sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    unfold BlockEquilibration.sectorKernel
    split_ifs with h
    · refine le_trans ?_ (hK σ τ h)
      rw [← sum_schedWeight_schedKernel, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
        mul_nonneg (schedWeight_nonneg w hw S) (schedKernel_nonneg hq' _ σ τ)
    · rw [mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun S _ => by rw [BlockEquilibration.sched_parity hq' _ h, mul_zero])
  have hPSD := choi_posSemidef_of_kernel hn hq G (fun S hS => (Finset.mem_filter.1 hS).2) (schedWeight w)
    (1 + δ) hKG
  have h1 := sum_accept_le_of_posSemidef Q₁ Q₂ hQ.symm x G _ _ hPSD
  have h2 := sum_accept_le_of_posSemidef Q₁ Q₂ hQ.symm x.compl G _ _ hPSD
  simp_rw [integral_accept_compl_circuit, integral_accept_compl_haar] at h2
  have hpB : ∑ S ∈ Bd, schedWeight w S ≤ p := (sum_untouched_le w hw hw1 T).trans hp
  have hw1' := sum_schedWeight w T hw1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Fin T → Edge n => EveryTouched S)] at hw1'
  have hA := (Finset.sum_filter_add_sum_filter_not univ (fun S : Fin T → Edge n => EveryTouched S)
    (fun S => schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q T)).symm
  have hBa : ∑ S ∈ Bd, schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q T ≤
      ∑ S ∈ Bd, schedWeight w S :=
    Finset.sum_le_sum fun S _ => mul_le_of_le_one_right (schedWeight_nonneg w hw S)
      (integral_accept_circuit_mem Q₁ Q₂ x S).2
  have hB0 : 0 ≤ ∑ S ∈ Bd, schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q T :=
    Finset.sum_nonneg fun S _ => mul_nonneg (schedWeight_nonneg w hw S) (integral_accept_circuit_mem Q₁ Q₂ x S).1
  have hc : ∑ S ∈ G, schedWeight w S * (1 - ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q T) =
      ∑ S ∈ G, schedWeight w S - ∑ S ∈ G, schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q T := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hc] at h2
  obtain ⟨hH0, hH1⟩ := integral_accept_haar_mem Q₁ Q₂ x
  have e1 := mul_le_of_le_one_right hδ hH1
  have e2 := mul_le_of_le_one_right hδ (by linarith : 1 - ∫ U : UG (Reg n q),
    accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ≤ 1)
  unfold annAdvantage
  rw [hA, abs_le]
  constructor <;> nlinarith

end StrongDesign
