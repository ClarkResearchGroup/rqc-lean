import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Model.TwoQueries.GateTwirl
import Designs.TwoCopies.VoterReduction.MixedTypes

/-!
# Lower bound on the advantage from pair influences, one forward and one backward query

For a suitable non-scalar one-site operator `a`, every random schedule `X`, every mixed pair of queries, every source
site `u` and every set `V` of target sites, some experiment has advantage at least
`(1 - q^(-2|V|)) / (1 - q^(-2n)) - ∑_{v ∈ V} Y.influence a u v`, where `Y = X` if the last query is `U†` or `Uᵀ`
and `Y = X.rev` if it is `U` or `Ū`.

The experiment prepares a Bell-type state, applies the Weyl shift on the site `u` between the queries, and measures
in a Bell basis whether the evolved Pauli string is trivial on `V`. For every single unitary its acceptance
probability is the weight of the evolved operator on Pauli strings that are trivial on `V`.

## Main results

* `influence_lower_set`: the bound above.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

namespace MixedLower

variable {n q : ℕ} [NeZero q]

/-! ## Pauli coefficients -/

/-- The coefficient of the Pauli string `s` in `M`. -/
def pc (M : Matrix (Reg n q) (Reg n q) ℂ) (s : PString n q) : ℂ := ((q : ℂ) ^ n)⁻¹ * ((pauli s)ᴴ * M).trace

theorem sum_pc_smul (M : Matrix (Reg n q) (Reg n q) ℂ) : ∑ s, pc M s • pauli s = M := by
  conv_rhs => rw [Rqc.eq_pauliStr_expansion M]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pc, mul_smul]
  rfl

omit [NeZero q] in
theorem ofReal_hsSq (A : Matrix (Reg n q) (Reg n q) ℂ) : ((hsSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [hsSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Parseval for a partial Pauli sum. -/
theorem hsSq_sum_smul (c : PString n q → ℂ) (F : Finset (PString n q)) :
    hsSq (∑ s ∈ F, c s • pauli s) = (q : ℝ) ^ n * ∑ s ∈ F, ‖c s‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_hsSq]
  have horth : ∀ s t : PString n q, ((pauli s)ᴴ * pauli t).trace = if s = t then (q : ℂ) ^ n else 0 :=
    fun s t => Rqc.trace_conjTranspose_pauliStr_mul s t
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
    Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, horth, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
    rw [← Complex.conj_mul', Complex.star_def]
    ring
  · intro t _ ht
    simp [ht]
  · exact fun h => absurd hs h

theorem hsSq_pauli (s : PString n q) : hsSq (pauli s) = (q : ℝ) ^ n := by
  simpa using hsSq_sum_smul (fun _ => (1 : ℂ)) {s}

theorem sum_norm_pc_of_unitary {M : Matrix (Reg n q) (Reg n q) ℂ} (hM : Mᴴ * M = 1) :
    ∑ s, ‖pc M s‖ ^ 2 = 1 := by
  have h := hsSq_sum_smul (pc M) Finset.univ
  rw [sum_pc_smul] at h
  have h1 : hsSq M = (q : ℝ) ^ n := by
    apply Complex.ofReal_injective
    rw [ofReal_hsSq, hM, Matrix.trace_one]
    simp
  rw [h1] at h
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  exact mul_left_cancel₀ hq0 (by rw [mul_one]; exact h.symm)

/-! ## The one-site average of a Pauli string -/

theorem siteAvg_pauli (v : Fin n) (s : PString n q) :
    siteAvg v (pauli s) = if s v = 0 then pauli s else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  ext i j
  have hsplit : ∀ x y : Reg n q, pauli s x y =
      weyl q (s v) (x v) (y v) * ∏ k ∈ Finset.univ.erase v, weyl q (s k) (x k) (y k) := fun x y =>
    (Finset.mul_prod_erase Finset.univ (fun k => weyl q (s k) (x k) (y k)) (Finset.mem_univ v)).symm
  have hupd : ∀ c : Fin q, pauli s (Function.update i v c) (Function.update j v c) =
      weyl q (s v) c c * ∏ k ∈ Finset.univ.erase v, weyl q (s k) (i k) (j k) := by
    intro c
    rw [hsplit]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have htr : ∑ c, weyl q (s v) c c = if s v = 0 then (q : ℂ) else 0 := Rqc.trace_weyl (s v)
  simp only [siteAvg, Matrix.of_apply, hupd, ← Finset.sum_mul, htr]
  by_cases hs : s v = 0
  · have h1 : weyl q (s v) (i v) (j v) = if i v = j v then 1 else 0 := by
      have h0 : weyl q (0 : Fin q × Fin q) = 1 := Rqc.weyl_zero
      rw [hs, h0, Matrix.one_apply]
    simp only [hs, ↓reduceIte]
    rw [hsplit i j, h1]
    split_ifs
    · rw [one_mul, mul_div_cancel_left₀ _ hq0]
    · rw [zero_mul]
  · simp [hs]

theorem sub_siteAvg_eq (v : Fin n) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    M - siteAvg v M = ∑ s ∈ Finset.univ.filter (fun s : PString n q => s v ≠ 0), pc M s • pauli s := by
  have hlin : ∀ c : PString n q → ℂ, siteAvg v (∑ s, c s • pauli s) = ∑ s, c s • siteAvg v (pauli s) := by
    intro c
    ext i j
    simp only [siteAvg, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i v = j v
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    · simp [h]
  have h2 : siteAvg v M = ∑ s, pc M s • siteAvg v (pauli s) := by
    conv_lhs => rw [← sum_pc_smul M]
    rw [hlin]
  rw [h2]
  conv_lhs => arg 1; rw [← sum_pc_smul M]
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [siteAvg_pauli]
  by_cases h : s v = 0 <;> simp [h]

theorem hsSq_sub_siteAvg (v : Fin n) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    hsSq (M - siteAvg v M) =
      (q : ℝ) ^ n * ∑ s ∈ Finset.univ.filter (fun s : PString n q => s v ≠ 0), ‖pc M s‖ ^ 2 := by
  rw [sub_siteAvg_eq, hsSq_sum_smul]

/-! ## The set of accepted labels -/

/-- The labels that are trivial on `V`. -/
def trivialOn (q : ℕ) [NeZero q] (V : Finset (Fin n)) : Finset (PString n q) :=
  Finset.univ.filter fun s => ∀ v ∈ V, s v = 0

theorem card_trivialOn (V : Finset (Fin n)) : (trivialOn q V).card = (q * q) ^ (n - V.card) := by
  have h : trivialOn q V = Fintype.piFinset fun i : Fin n =>
      if i ∈ V then ({0} : Finset (Fin q × Fin q)) else Finset.univ := by
    ext s
    simp only [trivialOn, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ V <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp

/-- The weight of a unitary on strings trivial on `V` is at least one minus the one-site weights. -/
theorem sum_trivialOn_ge (V : Finset (Fin n)) {M : Matrix (Reg n q) (Reg n q) ℂ} (hM : Mᴴ * M = 1) :
    1 - (∑ v ∈ V, hsSq (M - siteAvg v M)) / (q : ℝ) ^ n ≤ ∑ s ∈ trivialOn q V, ‖pc M s‖ ^ 2 := by
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hsum : (∑ v ∈ V, hsSq (M - siteAvg v M)) / (q : ℝ) ^ n =
      ∑ v ∈ V, ∑ s, if s v ≠ 0 then ‖pc M s‖ ^ 2 else 0 := by
    simp_rw [hsSq_sub_siteAvg]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hq0]
    simp_rw [Finset.sum_filter]
  rw [hsum, Finset.sum_comm]
  have hle : ∀ s : PString n q, ‖pc M s‖ ^ 2 ≤
      (if s ∈ trivialOn q V then ‖pc M s‖ ^ 2 else 0) + ∑ v ∈ V, if s v ≠ 0 then ‖pc M s‖ ^ 2 else 0 := by
    intro s
    have h0 : ∀ v ∈ V, 0 ≤ if s v ≠ 0 then ‖pc M s‖ ^ 2 else (0 : ℝ) := fun v _ => by
      split_ifs <;> positivity
    by_cases h : s ∈ trivialOn q V
    · simp only [h, ↓reduceIte]
      exact le_add_of_nonneg_right (Finset.sum_nonneg h0)
    · have h' : ∃ v ∈ V, s v ≠ 0 := by simpa [trivialOn] using h
      obtain ⟨v, hv, hsv⟩ := h'
      simp only [h, ↓reduceIte, zero_add]
      refine le_trans ?_ (Finset.single_le_sum h0 hv)
      simp [hsv]
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => hle s
  rw [sum_norm_pc_of_unitary hM, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter] at h
  linarith

/-! ## The experiments -/

/-- Some experiment accepts every unitary `U` with the weight of `Mf s₀ U` on the labels in `A`, and its Haar
average is given by the Haar kernel. -/
def HasExp (Q₁ Q₂ : Query) (Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ)
    (s₀ : PString n q) (A : Finset (PString n q)) : Prop :=
  ∃ x : Experiment n q (Reg n q),
    (∀ U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ), accept Q₁ Q₂ x U = ∑ s ∈ A, ‖pc (Mf s₀ U) s‖ ^ 2) ∧
    ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) = ∑ s ∈ A, haarKernel s₀ s

theorem HasExp.map_cq {Q₁ Q₂ : Query}
    {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}
    {s₀ : PString n q} {A : Finset (PString n q)} (h : HasExp Q₁ Q₂ Mf s₀ A) : HasExp (cq Q₁) (cq Q₂) Mf s₀ A := by
  obtain ⟨x, h1, h2⟩ := h
  refine ⟨conjExp x, fun U hU => ?_, ?_⟩
  · rw [accept_conjExp]
    exact h1 U hU
  · simp only [accept_conjExp]
    exact h2

theorem re_trace_effect_proj_sum {σ B : Type*} [Fintype σ] [DecidableEq σ] [Fintype B] {e : σ → B → ℂ}
    (he : Orth e) (A : Finset σ) (c : σ → ℂ) :
    (effect e A * proj (∑ s, c s • e s)).trace.re = ∑ s ∈ A, ‖c s‖ ^ 2 := by
  unfold effect
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hin : ∑ k, star (e t k) * (∑ s, c s • e s) k = c t := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ k, star (e t k) * (c s * e s k) = c s * (if t = s then 1 else 0) := by
      intro s
      rw [← he t s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this]
    simp
  have htr : (proj (e t) * proj (∑ s, c s • e s)).trace = c t * star (c t) := by
    rw [proj_mul_proj, hin, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← hin]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, star_sum, star_mul', star_star]
  rw [htr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hasExp_of_data {Q₁ Q₂ : Query}
    {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}
    (C : MixedCase n q Q₁ Q₂ Mf)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel)
    (V : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (hV : V ∈ unitary _)
    (β : PString n q → Reg n q → Reg n q → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ)
    (hY : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, (Q₂.apply U ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) * V *
      (Q₁.apply U ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) = ∑ s, ∑ i, ∑ k, Mf s U i k • β s i k)
    (hL : ∀ s s', Lg β s s' = C.W (Reg n q) s' * C.R (Reg n q) V s)
    (φ : Reg n q × Reg n q → ℂ) (hφ : ∑ z, φ z * star (φ z) = 1)
    (s₀ : PString n q) (e : PString n q → Reg n q × Reg n q → ℂ) (he : Orth e)
    (hv : ∀ s s', (C.W (Reg n q) s' * C.R (Reg n q) V s) *ᵥ φ = if s = s₀ then e s' else 0)
    (A : Finset (PString n q)) : HasExp Q₁ Q₂ Mf s₀ A := by
  let x : Experiment n q (Reg n q) :=
    { mkExp φ hφ V hV with
      E := effect e A, E_psd := effect_posSemidef e A, E_le_one := one_sub_effect_posSemidef he A }
  have hxV : x.V = V := rfl
  have hxρ : x.ρ = proj φ := rfl
  have hxE : x.E = effect e A := rfl
  refine ⟨x, fun U _ => ?_, ?_⟩
  · have hexp : ∀ s, (∑ i, ∑ k, Mf s U i k • β s i k) = ∑ s', pc (Mf s U) s' • Lg β s s' := by
      intro s
      have hM : ∀ i k, Mf s U i k = ∑ s', pc (Mf s U) s' * pauli s' i k := by
        intro i k
        conv_lhs => rw [← sum_pc_smul (Mf s U)]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Lg, Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul, ← hM]
    have hvec : (∑ s, ∑ s', pc (Mf s U) s' • Lg β s s') *ᵥ φ = ∑ s', pc (Mf s₀ U) s' • e s' := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hL, hv]
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    unfold accept output
    simp only [hxV, hxρ, hxE]
    rw [hY U]
    simp_rw [hexp]
    rw [conj_proj, hvec, re_trace_effect_proj_sum he]
  · have h := integral_re_trace_output C x x.E (haar (Reg n q))
      (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val haarKernel covH
    change ∫ U : UG (Reg n q), (x.E * output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re
      ∂haar (Reg n q) = _
    rw [h]
    have ha : ∀ s s' : PString n q,
        (x.E * ((C.W (Reg n q) s' * C.R (Reg n q) x.V s) * x.ρ *
          (C.W (Reg n q) s' * C.R (Reg n q) x.V s)ᴴ)).trace.re =
        if s = s₀ then (if s' ∈ A then 1 else 0) else 0 := by
      intro s s'
      rw [hxV, hxρ, hxE, conj_proj, hv]
      by_cases hs : s = s₀
      · simp only [hs, ↓reduceIte]
        exact re_trace_effect_proj he A s'
      · have h0 : proj (0 : Reg n q × Reg n q → ℂ) = 0 := by
          ext i j
          simp [proj, Matrix.vecMulVec]
        simp [hs, h0]
    simp_rw [ha]
    rw [Finset.sum_eq_single s₀]
    · simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · intro s _ hs
      simp [hs]
    · simp

section Cases

variable (hq : 2 ≤ q) (hn : 1 ≤ n) (s₀ : PString n q) (A : Finset (PString n q))

include hq hn

theorem hasExp_fwd_adj : HasExp Query.fwd Query.adj tw1 s₀ A := by
  refine hasExp_of_data caseA (covHaar1 haarPauliTwirl hq hn)
    (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) (kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s₀))
    (betaAB _) (fun U => Y_fwdadj U _) (fun s s' => Lg_betaAB _ s s')
    (fun z => omega0 n q z / cc n q) sum_omega0 s₀ bellA orth_bellA ?_ A
  intro s s'
  change ((pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) *
    ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ Vs (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) s)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, Vs_pauli_kron]
  split_ifs
  · rw [Matrix.one_kronecker_one, Matrix.one_mulVec, kron_one_mulVec_omega0]
    rfl
  · rw [Matrix.kronecker_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]

theorem hasExp_adj_fwd : HasExp Query.adj Query.fwd tw2 s₀ A := by
  refine hasExp_of_data caseB (covHaar2 haarPauliTwirl hq hn)
    (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) (kron_one_mem_unitary (Rqc.pauliStr_mem_unitary s₀))
    (betaAB _) (fun U => Y_adjfwd U _) (fun s s' => Lg_betaAB _ s s')
    (fun z => omega0 n q z / cc n q) sum_omega0 s₀ bellA orth_bellA ?_ A
  intro s s'
  change ((pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) *
    ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ Vs (pauli s₀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) s)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, Vs_pauli_kron]
  split_ifs
  · rw [Matrix.one_kronecker_one, Matrix.one_mulVec, kron_one_mulVec_omega0]
    rfl
  · rw [Matrix.kronecker_zero, Matrix.zero_mulVec, Matrix.mulVec_zero]

theorem hasExp_fwd_conj : HasExp Query.fwd Query.conj tw2 s₀ A := by
  refine hasExp_of_data caseC (covHaar2 haarPauliTwirl hq hn)
    (swapMat n q) swapMat_mem_unitary (betaC _) (fun U => Y_fwdconj U _) (fun s s' => Lg_betaC _ s s')
    (bellA s₀) (sum_bellA_self s₀) s₀ bellT orth_bellT ?_ A
  intro s s'
  change (((pauli s')ᵀ ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) * RC (swapMat n q) s) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, RC_swap_mulVec]
  split_ifs
  · rw [kron_one_mulVec_omega0]
    ext z
    simp [bellT, Matrix.transpose_apply]
  · rw [Matrix.mulVec_zero]

theorem hasExp_trans_adj : HasExp Query.trans Query.adj tw1 s₀ A := by
  refine hasExp_of_data caseE (covHaar1 haarPauliTwirl hq hn)
    (swapMat n q) swapMat_mem_unitary (betaE _) (fun U => Y_transadj U _) (fun s s' => Lg_betaE _ s s')
    (bellT s₀) (sum_bellT_self s₀) s₀ bellA orth_bellA ?_ A
  intro s s'
  change ((pauli s' ⊗ₖ (1 : Matrix (Reg n q) (Reg n q) ℂ)) * RE (swapMat n q) s) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, RE_swap_mulVec]
  split_ifs
  · rw [kron_one_mulVec_omega0]
    rfl
  · rw [Matrix.mulVec_zero]

theorem hasExp_of_mixed (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) :
    HasExp Q₁ Q₂ (if Q₂ = .adj ∨ Q₂ = .trans then tw1 else tw2) s₀ A := by
  cases Q₁ <;> cases Q₂ <;> simp only [Query.forward, ne_eq, not_true_eq_false] at hQ <;>
    simp only [reduceCtorEq, or_false, or_true, ↓reduceIte]
  · exact hasExp_fwd_adj hq hn s₀ A
  · exact hasExp_fwd_conj hq hn s₀ A
  · exact hasExp_trans_adj hq hn s₀ A
  · exact (hasExp_adj_fwd hq hn s₀ A).map_cq
  · exact hasExp_adj_fwd hq hn s₀ A
  · exact (hasExp_trans_adj hq hn s₀ A).map_cq
  · exact (hasExp_fwd_conj hq hn s₀ A).map_cq
  · exact (hasExp_fwd_adj hq hn s₀ A).map_cq

end Cases

/-! ## Averaging over the gates and the schedule -/

omit [NeZero q] in
theorem integral_circuit_congr {L L' : ℕ} (h : L = L') (S : Fin L → Edge n) (T : Fin L' → Edge n)
    (hST : ∀ k, S k = T (Fin.cast h k)) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, F (circuit S g) ∂gateMeasure q L = ∫ g, F (circuit T g) ∂gateMeasure q L' := by
  subst h
  have : S = T := funext fun k => by simpa using hST k
  rw [this]

omit [NeZero q] in
theorem conjTranspose_circuit {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) :
    (circuit S g)ᴴ = circuit (rev S) fun k => (g (Fin.rev k))⁻¹ := by
  unfold circuit
  rw [Matrix.conjTranspose_list_prod]
  congr 1
  rw [List.map_reverse, List.reverse_reverse]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < L := by simpa using h1
  have hinv : ∀ u : UG (Fin q × Fin q), ((u⁻¹ : UG (Fin q × Fin q)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)ᴴ := fun _ => rfl
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  rw [Mixed.conjTranspose_embedGate, hinv]
  have hr' : Fin.rev (⟨L - 1 - k, by omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
  simp [rev, Function.comp, hr']

omit [NeZero q] in
theorem integral_conjTranspose_circuit {L : ℕ} (S : Fin L → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, F (circuit S g)ᴴ ∂gateMeasure q L = ∫ g, F (circuit (rev S) g) ∂gateMeasure q L := by
  let e : (Fin L → UG (Fin q × Fin q)) ≃ᵐ (Fin L → UG (Fin q × Fin q)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin L => UG (Fin q × Fin q)) Fin.revPerm).trans
      (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.inv (UG (Fin q × Fin q)))
  have he : MeasurePreserving e (gateMeasure q L) (gateMeasure q L) := by
    have h1 := measurePreserving_piCongrLeft (fun _ : Fin L => haar (Fin q × Fin q)) Fin.revPerm
    have h2 := measurePreserving_pi (fun _ : Fin L => haar (Fin q × Fin q)) (fun _ => haar (Fin q × Fin q))
      fun _ => Measure.measurePreserving_inv (haar (Fin q × Fin q))
    exact h2.comp h1
  have hev : ∀ g k, e g k = (g (Fin.rev k))⁻¹ := by
    intro g k
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin L => UG (Fin q × Fin q)) Fin.revPerm g
      (Fin.rev k)
    simp only [Fin.revPerm_apply, Fin.rev_rev] at h
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin L => UG (Fin q × Fin q)) Fin.revPerm g k)⁻¹ = _
    rw [h]
  have h := he.integral_comp' (fun g => F (circuit (rev S) g))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have : e g = fun k => (g (Fin.rev k))⁻¹ := funext (hev g)
  simp only [this, conjTranspose_circuit]

omit [NeZero q] in
theorem integral_conjTranspose_list (S : List (Edge n)) (F : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    ∫ g, F (circuit S.get g)ᴴ ∂gateMeasure q S.length =
      ∫ g, F (circuit S.reverse.get g) ∂gateMeasure q S.reverse.length := by
  rw [integral_conjTranspose_circuit]
  refine integral_circuit_congr List.length_reverse.symm _ _ (fun k => ?_) F
  simp only [rev, Function.comp, List.get_eq_getElem, List.getElem_reverse, Fin.val_cast, Fin.val_rev]
  congr 1
  omega

omit [NeZero q] in
theorem continuous_accept (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α)
    {G : Type*} [TopologicalSpace G] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => accept Q₁ Q₂ x (Ψ g) := by
  unfold accept
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_output_entry Q₁ Q₂ x hΨ j i)

omit [NeZero q] in
theorem continuous_hsSq_sub_siteAvg (v : Fin n) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => hsSq (Ψ g - siteAvg v (Ψ g)) := by
  have hentry : ∀ i j, Continuous fun g => Ψ g i j := fun i j => hΨ.matrix_elem i j
  unfold hsSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine (Continuous.norm ?_).pow 2
  simp only [Matrix.sub_apply, siteAvg, Matrix.of_apply]
  refine (hentry i j).sub ?_
  split_ifs
  · exact (continuous_finsetSum _ fun c _ => hentry _ _).div_const _
  · exact continuous_const

/-- The bound for one schedule, averaged over the gates. -/
theorem integral_accept_ge {L : ℕ} (S : Fin L → Edge n) (V : Finset (Fin n)) (Q₁ Q₂ : Query)
    (x : Experiment n q (Reg n q)) (M : Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ)
    (hM : Continuous M) (hu : ∀ U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ), (M U)ᴴ * M U = 1)
    (hacc : ∀ U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ),
      accept Q₁ Q₂ x U = ∑ s ∈ trivialOn q V, ‖pc (M U) s‖ ^ 2) :
    1 - (∑ v ∈ V, ∫ g, hsSq (M (circuit S g) - siteAvg v (M (circuit S g))) ∂gateMeasure q L) / (q : ℝ) ^ n ≤
      ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L := by
  have hint : ∀ v, Integrable (fun g => hsSq (M (circuit S g) - siteAvg v (M (circuit S g)))) (gateMeasure q L) :=
    fun v => integrable_gate_of_continuous (continuous_hsSq_sub_siteAvg v (hM.comp (continuous_circuit S)))
  have hsum := integrable_finsetSum V fun v _ => hint v
  have h := integral_mono ((integrable_const (1 : ℝ)).sub (hsum.div_const ((q : ℝ) ^ n)))
    (integrable_gate_of_continuous (continuous_accept Q₁ Q₂ x (continuous_circuit S)))
    fun g => by
      have hU := circuit_mem_unitary S g
      change 1 - (∑ v ∈ V, hsSq (M (circuit S g) - siteAvg v (M (circuit S g)))) / (q : ℝ) ^ n ≤ _
      rw [hacc _ hU]
      exact sum_trivialOn_ge V (hu _ hU)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hsum.div_const _), integral_div,
    integral_finsetSum _ fun v _ => hint v] at h
  simpa using h

/-! ## The operator at the source site -/

omit [NeZero q] in
theorem siteOp_weyl [NeZero q] (u : Fin n) (l : Fin q × Fin q) :
    siteOp u (weyl q l) = pauli (Function.update (0 : PString n q) u l) := by
  ext i j
  have h0 : weyl q (0 : Fin q × Fin q) = 1 := Rqc.weyl_zero
  have hprod : pauli (Function.update (0 : PString n q) u l) i j =
      weyl q l (i u) (j u) * ∏ k ∈ Finset.univ.erase u, if i k = j k then (1 : ℂ) else 0 := by
    change ∏ k, weyl q (Function.update (0 : PString n q) u l k) (i k) (j k) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Pi.zero_apply, h0, Matrix.one_apply]
  rw [hprod, Finset.prod_boole]
  simp only [siteOp, Matrix.of_apply, Finset.mem_erase, Finset.mem_univ, and_true, mul_ite, mul_one, mul_zero]

end MixedLower

open MixedLower in
/-- **Lower bound for a set of target sites.** For a suitable non-scalar `a`, every random schedule, every pair of
one forward and one backward query, every site `u` and every set `V` of sites, some experiment has advantage at least
`(1 - q^(-2|V|)) / (1 - q^(-2n)) - ∑_{v ∈ V} Y.influence a u v`, with `Y = X` if the last query is `U†` or `Uᵀ`
and `Y = X.rev` otherwise. The experiment accepts a unitary `U` with the weight of `U† P U` (last query `U†` or `Uᵀ`) or
`U P U†` (otherwise) on the Pauli strings that are trivial on `V`, for a Pauli string `P = P_{s₀}`. -/
theorem influence_lower_set {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∃ a : Matrix (Fin q) (Fin q) ℂ, NotScalar a ∧
      ∀ (X : RandomSchedule n) (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward → ∀ (u : Fin n) (V : Finset (Fin n)),
        ∃ (s₀ : PString n q) (x : Experiment n q (Reg n q)),
          (∀ U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ), accept Q₁ Q₂ x U =
            ∑ s ∈ trivialOn q V, ‖pc ((if Q₂ = .adj ∨ Q₂ = .trans then tw1 else tw2) s₀ U) s‖ ^ 2) ∧
          (1 - 1 / (q : ℝ) ^ (2 * V.card)) / (1 - 1 / (q : ℝ) ^ (2 * n)) -
              ∑ v ∈ V, (if Q₂ = .adj ∨ Q₂ = .trans then X else X.rev).influence a u v ≤
            X.advantage Q₁ Q₂ x := by
  set l₀ : Fin q × Fin q := (⟨1, hq⟩, 0) with hl₀
  have hl0 : l₀ ≠ 0 := by
    intro h
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp [hl₀] at this
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have htr : (weyl q l₀).trace = 0 := by
    have h : (weyl q l₀).trace = if l₀ = 0 then (q : ℂ) else 0 := Rqc.trace_weyl l₀
    rw [h]
    simp only [hl0, ↓reduceIte]
  refine ⟨weyl q l₀, ?_, ?_⟩
  · intro c hc
    have hc0 : c = 0 := by
      rw [hc, Matrix.trace_smul, Matrix.trace_one] at htr
      simpa [hq0] using htr
    have hun : (weyl q l₀)ᴴ * weyl q l₀ = 1 := Rqc.conjTranspose_weyl_mul_self l₀
    rw [hc, hc0, zero_smul, Matrix.mul_zero] at hun
    exact zero_ne_one hun
  intro X Q₁ Q₂ hQ u V
  set s₀ : PString n q := Function.update 0 u l₀ with hs₀
  have hs0 : s₀ ≠ 0 := by
    intro h
    have := congrFun h u
    rw [hs₀, Function.update_self] at this
    exact hl0 this
  obtain ⟨x, hacc, hhaar⟩ := hasExp_of_mixed hq hn s₀ (trivialOn q V) Q₁ Q₂ hQ
  refine ⟨s₀, x, hacc, ?_⟩
  -- the denominator of the influence
  have hden : hsSq (siteOp (n := n) u (weyl q l₀) - siteAvg u (siteOp u (weyl q l₀))) = (q : ℝ) ^ n := by
    have h1 : s₀ u ≠ 0 := by rw [hs₀, Function.update_self]; exact hl0
    rw [siteOp_weyl, ← hs₀, siteAvg_pauli]
    simp only [h1, ↓reduceIte, sub_zero]
    exact hsSq_pauli s₀
  -- the Haar average
  have hH : ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      1 - (1 - 1 / (q : ℝ) ^ (2 * V.card)) / (1 - 1 / (q : ℝ) ^ (2 * n)) := by
    have h0 : (0 : PString n q) ∈ trivialOn q V := by simp [trivialOn]
    have hk : ∀ s : PString n q, haarKernel s₀ s =
        (1 - if s = 0 then (1 : ℝ) else 0) / ((q : ℝ) ^ (2 * n) - 1) := by
      intro s
      unfold haarKernel
      simp only [hs0, ↓reduceIte]
      split_ifs <;> simp
    rw [hhaar]
    simp_rw [hk]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq' (trivialOn q V)]
    simp only [h0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one, card_trivialOn]
    have hV : V.card ≤ n := by simpa using Finset.card_le_univ V
    have hQ1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpow : ((q * q) ^ (n - V.card) : ℝ) = (q : ℝ) ^ (2 * n) / (q : ℝ) ^ (2 * V.card) := by
      rw [eq_div_iff (pow_ne_zero _ (by positivity)), ← pow_two, ← pow_mul, ← pow_add]
      congr 1
      omega
    have h1 : (1 : ℝ) < (q : ℝ) ^ (2 * n) := one_lt_pow₀ hQ1 (by omega)
    have h2 : (q : ℝ) ^ (2 * n) - 1 ≠ 0 := by linarith
    have h3 : (q : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have h4 : (q : ℝ) ^ (2 * V.card) ≠ 0 := by positivity
    push_cast
    rw [hpow]
    field_simp
    ring
  -- the circuit average
  have hC : 1 - ∑ v ∈ V, (if Q₂ = .adj ∨ Q₂ = .trans then X else X.rev).influence (weyl q l₀) u v ≤
      X.mean (fun S => ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂ gateMeasure q S.length) := by
    set G : Fin n → List (Edge n) → ℝ := fun v S =>
      ∫ g, hsSq ((circuit S.get g)ᴴ * pauli s₀ * circuit S.get g -
        siteAvg v ((circuit S.get g)ᴴ * pauli s₀ * circuit S.get g)) ∂ gateMeasure q S.length with hG
    have hinf : ∀ (Y : RandomSchedule n) (v : Fin n),
        Y.influence (weyl q l₀) u v = Y.mean (G v) / (q : ℝ) ^ n := by
      intro Y v
      unfold RandomSchedule.influence
      rw [hden, siteOp_weyl, ← hs₀]
    have key : ∀ (W : List (Edge n) → List (Edge n)),
        (∀ S : List (Edge n), 1 - (∑ v ∈ V, G v (W S)) / (q : ℝ) ^ n ≤
          ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂ gateMeasure q S.length) →
        1 - ∑ v ∈ V, X.mean (fun S => G v (W S)) / (q : ℝ) ^ n ≤
          X.mean (fun S => ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂ gateMeasure q S.length) := by
      intro W h
      have h' := X.mean_mono h
      rw [X.mean_sub, X.mean_const] at h'
      have e : X.mean (fun S => (∑ v ∈ V, G v (W S)) / (q : ℝ) ^ n) =
          ∑ v ∈ V, X.mean (fun S => G v (W S)) / (q : ℝ) ^ n := by
        simp only [div_eq_inv_mul]
        rw [X.mean_const_mul, X.mean_sum, Finset.mul_sum]
      rwa [e] at h'
    have huni : ∀ A B : Matrix (Reg n q) (Reg n q) ℂ, A ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) →
        B ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) → (A * B)ᴴ * (A * B) = 1 := by
      intro A B hA hB
      exact (Unitary.mem_iff.mp (mul_mem hA hB)).1
    have hP : pauli s₀ ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := Rqc.pauliStr_mem_unitary s₀
    by_cases hc : Q₂ = .adj ∨ Q₂ = .trans
    · simp only [hc, ↓reduceIte] at hacc ⊢
      simp_rw [hinf]
      refine key id fun S => ?_
      refine integral_accept_ge S.get V Q₁ Q₂ x (tw1 s₀) (continuous_tw1 s₀) (fun U hU => ?_) hacc
      exact huni _ _ (mul_mem (Unitary.star_mem hU) hP) hU
    · simp only [hc, ↓reduceIte] at hacc ⊢
      simp_rw [hinf, RandomSchedule.mean_rev]
      refine key List.reverse fun S => ?_
      have h := integral_accept_ge S.get V Q₁ Q₂ x (tw2 s₀) (continuous_tw2 s₀)
        (fun U hU => huni _ _ (mul_mem hU hP) (Unitary.star_mem hU)) hacc
      have e : ∀ v, ∫ g, hsSq (tw2 s₀ (circuit S.get g) - siteAvg v (tw2 s₀ (circuit S.get g)))
          ∂gateMeasure q S.length = G v S.reverse := by
        intro v
        have := integral_conjTranspose_list S
          (fun U => hsSq (Uᴴ * pauli s₀ * U - siteAvg v (Uᴴ * pauli s₀ * U)))
        simpa only [Matrix.conjTranspose_conjTranspose, tw2, hG] using this
      simp_rw [e] at h
      exact h
  unfold RandomSchedule.advantage
  refine le_trans ?_ (le_abs_self _)
  rw [hH]
  linarith

end StrongDesign
