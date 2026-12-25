import Designs.Strong.Additive.HigherMoments.Matchings.OneStateDefs
import Designs.Strong.Additive.HigherMoments.Matchings.OneLayer
import Designs.KCopies.Averages.TotalVariation

/-!
# Averages over matching layers and over sets of sites

## Main results

* `matchAvg_succ_right`: the last layer split off a history;
* `permAvg_map_eq_setAvg`: the image of a fixed set of `m` sites under a uniform permutation is a uniform set of `m`
  sites;
* `matchOut`: the averaged channel of `T` matching layers; `matchOut_succ`: its last layer;
* `Drel_matchOut_le`: joint convexity, `D(Φ_T ρ‖Eρ) ≤ E D(Φ_l ρ‖Eρ)`;
* **`parErrLe_matchLaw_of_Drel`**: an averaged entropy bound `2 θ²` gives parallel error `θ` for `matchLaw`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q p p' : ℕ}

/-! ## One layer -/

/-- The average over one uniform matching layer. -/
def permAvg (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) : ℝ := (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ

theorem permAvg_const (c : ℝ) : permAvg n (fun _ => c) = c := by
  unfold permAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos n).ne'), one_mul]

theorem permAvg_mono {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ, f σ ≤ g σ) : permAvg n f ≤ permAvg n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem permAvg_add (f g : Equiv.Perm (Fin n) → ℝ) :
    permAvg n (fun σ => f σ + g σ) = permAvg n f + permAvg n g := by
  unfold permAvg
  rw [Finset.sum_add_distrib, mul_add]

theorem permAvg_sub (f g : Equiv.Perm (Fin n) → ℝ) :
    permAvg n (fun σ => f σ - g σ) = permAvg n f - permAvg n g := by
  unfold permAvg
  rw [Finset.sum_sub_distrib, mul_sub]

theorem permAvg_const_mul (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    permAvg n (fun σ => c * f σ) = c * permAvg n f := by
  unfold permAvg
  rw [← Finset.mul_sum]
  ring

theorem permAvg_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    permAvg n (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, permAvg n (f i) := by
  unfold permAvg
  rw [Finset.sum_comm, Finset.mul_sum]

theorem matchSched_one (σ : Fin 1 → Equiv.Perm (Fin n)) : matchSched σ = matchLayer (σ 0) := by
  simp [matchSched]

theorem matchAvg_one (F : List (Edge n) → ℝ) : matchAvg n 1 F = permAvg n fun σ => F (matchLayer σ) := by
  unfold matchAvg permAvg
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  have hc : Fintype.card (Fin 1 → Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, pow_one]
  rw [hc, matchSched_one]
  rfl

/-- The last layer of a history split off. -/
theorem matchAvg_succ_right (s : ℕ) (F : List (Edge n) → ℝ) :
    matchAvg n (s + 1) F = matchAvg n s fun l => permAvg n fun σ => F (l ++ matchLayer σ) := by
  rw [matchAvg_append s 1]
  simp only [matchAvg_one]

theorem matchAvg_zero (F : List (Edge n) → ℝ) : matchAvg n 0 F = F [] := by
  unfold matchAvg
  simp [matchSched_zero]

/-! ## Sets of sites -/

/-- The image of a fixed set `J` under a uniform permutation is a uniform set of the same size. -/
theorem permAvg_map_eq_setAvg (J : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    permAvg n (fun v => f (J.map v.toEmbedding)) = setAvg n J.card f := by
  classical
  set P := (Finset.univ : Finset (Fin n)).powersetCard J.card with hP
  set φ : Equiv.Perm (Fin n) → Finset (Fin n) := fun v => J.map v.toEmbedding with hφ
  have hmem : ∀ v ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), φ v ∈ P := fun v _ => by
    rw [hP, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_map _⟩
  set N : Finset (Fin n) → ℕ := fun A => (Finset.univ.filter fun v => φ v = A).card with hN
  -- all fibres have the same size
  have hfib : ∀ A ∈ P, N A = N J := by
    intro A hA
    rw [hP, Finset.mem_powersetCard] at hA
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), J.map τ.toEmbedding = A := by
      have h : Fintype.card {x // x ∈ J} = Fintype.card {x // x ∈ A} := by
        rw [Fintype.card_coe, Fintype.card_coe, hA.2]
      set e := Fintype.equivOfCardEq h with he
      refine ⟨e.extendSubtype, ?_⟩
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map]; exact hA.2.le)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact e.extendSubtype_mem x hx
    have hcomp : ∀ v : Equiv.Perm (Fin n), φ (τ * v) = (φ v).map τ.toEmbedding := fun v => by
      simp only [hφ, Finset.map_map]
      rfl
    refine (Finset.card_equiv (Equiv.mulLeft τ) fun v => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, hcomp]
    constructor
    · intro h
      rw [h, hτ]
    · intro h
      rw [← hτ] at h
      exact Finset.map_injective _ h
  have hsum : ∀ g : Finset (Fin n) → ℝ, ∑ v, g (φ v) = (N J : ℝ) * ∑ A ∈ P, g A := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to' hmem g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact hfib A hA
  have hcount : (n.factorial : ℝ) = (N J : ℝ) * P.card := by
    have h := hsum fun _ => 1
    simpa [Fintype.card_perm] using h
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hNJ : (N J : ℝ) ≠ 0 := fun h => hfac (by rw [hcount, h, zero_mul])
  have hPc : (P.card : ℝ) ≠ 0 := fun h => hfac (by rw [hcount, h, mul_zero])
  show (n.factorial : ℝ)⁻¹ * ∑ v, f (φ v) = (P.card : ℝ)⁻¹ * ∑ A ∈ P, f A
  rw [hsum f, hcount]
  field_simp

theorem setAvg_mono {m : ℕ} {f g : Finset (Fin n) → ℝ} (h : ∀ A : Finset (Fin n), A.card = m → f A ≤ g A) :
    setAvg n m f ≤ setAvg n m g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA => h A (Finset.mem_powersetCard.1 hA).2)
    (inv_nonneg.2 (Nat.cast_nonneg _))

theorem setAvg_nonneg {m : ℕ} {f : Finset (Fin n) → ℝ} (h : ∀ A : Finset (Fin n), A.card = m → 0 ≤ f A) :
    0 ≤ setAvg n m f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun A hA => h A (Finset.mem_powersetCard.1 hA).2)

theorem setAvg_add {m : ℕ} (f g : Finset (Fin n) → ℝ) :
    setAvg n m (fun A => f A + g A) = setAvg n m f + setAvg n m g := by
  unfold setAvg
  rw [Finset.sum_add_distrib, mul_add]

theorem setAvg_le_const {m : ℕ} (hm : m ≤ n) {f : Finset (Fin n) → ℝ} {c : ℝ}
    (h : ∀ A : Finset (Fin n), A.card = m → f A ≤ c) : setAvg n m f ≤ c := by
  refine (setAvg_mono (g := fun _ => c) h).trans (le_of_eq ?_)
  have hc : (((Finset.univ : Finset (Fin n)).powersetCard m).card : ℝ) ≠ 0 := by
    have : 0 < ((Finset.univ : Finset (Fin n)).powersetCard m).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hm
    exact_mod_cast this.ne'
  unfold setAvg
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-! ## The averaged channel -/

variable (p p') (α : Type*) [Fintype α] [DecidableEq α]

/-- The averaged channel of `T` independent matching layers in the sector `(p, p')`. -/
def matchOut (n T : ℕ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  ∑ σ : Fin T → Equiv.Perm (Fin n),
    (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • chanList p p' α (matchSched σ)

theorem matchOut_apply (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n T X = ∑ σ : Fin T → Equiv.Perm (Fin n),
      (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ • chanList p p' α (matchSched σ) X := by
  simp only [matchOut, LinearMap.sum_apply, LinearMap.smul_apply]

theorem re_trace_mul_matchOut (T : ℕ) (M X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (M * matchOut p p' α n T X).trace.re = matchAvg n T fun l => (M * chanList p p' α l X).trace.re := by
  rw [matchOut_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  unfold matchAvg
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem sum_matchWeight (T : ℕ) :
    ∑ _σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (card_matchIdx_pos (n := n) (T := T)).ne']

theorem matchOut_zero (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n 0 X = X := by
  rw [matchOut_apply]
  simp [matchSched_zero]

/-- The last layer of the averaged channel. -/
theorem matchOut_succ (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    matchOut p p' α n (T + 1) X = layerAvg p p' α (matchOut p p' α n T X) := by
  have hc : ∀ m, Fintype.card (Fin m → Equiv.Perm (Fin n)) = n.factorial ^ m := fun m => by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  have hs : ∀ (σ : Equiv.Perm (Fin n)) (τ : Fin T → Equiv.Perm (Fin n)),
      matchSched (Fin.snoc τ σ : Fin (T + 1) → Equiv.Perm (Fin n)) = matchSched τ ++ matchLayer σ := by
    intro σ τ
    unfold matchSched
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hcast : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      (n.factorial : ℂ)⁻¹ • Y = (n.factorial : ℝ)⁻¹ • Y := by
    intro Y
    rw [← Complex.coe_smul]
    push_cast
    rfl
  unfold layerAvg
  rw [hcast, Finset.smul_sum, matchOut_apply,
    ← (Fin.snocEquiv fun _ : Fin (T + 1) => Equiv.Perm (Fin n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [matchOut_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have e : (Fin.snocEquiv fun _ : Fin (T + 1) => Equiv.Perm (Fin n)) (σ, τ) = Fin.snoc τ σ := rfl
  rw [e, hs, chanList_append, LinearMap.map_smul_of_tower, smul_smul, hc, hc]
  congr 1
  push_cast
  rw [pow_succ, mul_inv, mul_comm]

theorem haarCE_matchOut (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (matchOut p p' α n T X) = haarCE p p' α X := by
  rw [matchOut_apply, map_sum]
  simp only [LinearMap.map_smul_of_tower, haarCE_chanList]
  rw [← Finset.sum_smul, sum_matchWeight, one_smul]

theorem trace_matchOut (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (matchOut p p' α n T X).trace = X.trace := by
  rw [matchOut_apply, trace_sum]
  simp only [trace_smul, trace_chanList]
  rw [← Finset.sum_smul, sum_matchWeight, one_smul]

/-- **Joint convexity**: the averaged output is as close to the Haar average as the outputs are on average. -/
theorem Drel_matchOut_le (T : ℕ) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel (matchOut p p' α n T ρ) (haarCE p p' α ρ) ≤
      matchAvg n T fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ) := by
  have h := Rqc.Drel_sum_smul_le (Finset.univ : Finset (Fin T → Equiv.Perm (Fin n)))
    (fun _ => (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹)
    (fun σ => chanList p p' α (matchSched σ) ρ) (fun _ => haarCE p p' α ρ)
    (fun _ _ => inv_nonneg.2 (card_matchIdx_pos).le) (sum_matchWeight T)
    (fun σ _ => posDef_chanList p p' α _ hρ) (fun _ _ => (isCondExp_haarCE p p' α).posDef hρ)
  rw [← Finset.sum_smul, sum_matchWeight, one_smul, ← matchOut_apply] at h
  exact h

theorem matchOut_mem_stateSet (T : ℕ) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) : matchOut p p' α n T ρ ∈ Rqc.stateSet (PReg n q p p' × α) := by
  rw [matchOut_apply]
  refine ⟨Rqc.posSemidef_sum_smul _ _ _ (fun _ _ => inv_nonneg.2 (card_matchIdx_pos).le)
      (fun σ _ => (mem_stateSet_chanList p p' α _ hρ).1),
    Rqc.re_trace_sum_smul_of_state _ _ _ (sum_matchWeight T) (fun σ _ => (mem_stateSet_chanList p p' α _ hρ).2)⟩

/-- The parallel error of `matchLaw` from the total variation distance of the averaged channel. -/
theorem parErrLe_matchLaw_of_matchOut {T : ℕ} {ε : ℝ}
    (h : ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω]
      (M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
      ∀ ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
        (1 / 2 : ℝ) * ∑ o, |(M o * matchOut p p' α n T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤ ε) :
    ParErrLe (matchLaw n q T) p p' ε := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have e1 : ∀ o, matchLaw n q T (fun U => parProb t U o) = (t.M o * matchOut p p' α n T t.ρ).trace.re := by
    intro o
    rw [re_trace_mul_matchOut]
    refine matchAvg_congr fun σ => ?_
    rw [lawAvg_parProb, circChan_eq_chanList, List.ofFn_get]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = (t.M o * haarCE p p' α t.ρ).trace.re :=
    fun o => haarLaw_parProb p p' t o
  show (1 / 2 : ℝ) * ∑ o, |matchLaw n q T (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ ε
  simp only [e1, e2]
  exact h α Ω t.M t.M_psd t.M_sum t.ρ hρ

/-- **An averaged entropy bound gives the parallel error.** If `E D(Φ_l σ‖Eσ) ≤ 2 θ²` over `T` matching layers for
every positive definite state `σ` with any reference, then `matchLaw n q T` has parallel error `θ` in the sector. -/
theorem parErrLe_matchLaw_of_Drel {T : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      σ ∈ Rqc.stateSet (PReg n q p p' × α) → σ.PosDef →
        (matchAvg n T fun l => Rqc.Drel (chanList p p' α l σ) (haarCE p p' α σ)) ≤ 2 * θ ^ 2) :
    ParErrLe (matchLaw n q T) p p' θ := by
  refine parErrLe_matchLaw_of_matchOut p p' fun α Ω _ _ _ M hM hsum ρ hρ => ?_
  have hΦc := (matchOut (q := q) p p' α n T).continuous_of_finiteDimensional
  have hEc := (haarCE (n := n) (q := q) p p' α).continuous_of_finiteDimensional
  have hc : Continuous fun σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ =>
      (1 / 2 : ℝ) * ∑ o, |(M o * matchOut p p' α n T σ).trace.re - (M o * haarCE p p' α σ).trace.re| :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      ((Complex.continuous_re.comp (continuous_const.matrix_mul hΦc).matrix_trace).sub
        (Complex.continuous_re.comp (continuous_const.matrix_mul hEc).matrix_trace)).abs)
  refine Rqc.le_of_le_on_posDef (g := fun _ => θ) hρ hc.continuousWithinAt continuousWithinAt_const ?_
  intro σ hσ hσpd
  have hE : (haarCE p p' α σ).PosDef := (isCondExp_haarCE p p' α).posDef hσpd
  have hE1 : (haarCE p p' α σ).trace.re = 1 := by
    rw [(isCondExp_haarCE p p' α).trace]; exact hσ.2
  exact Rqc.tv_povm_le_of_Drel_le M hM hsum (matchOut_mem_stateSet p p' α T hσ) hE hE1 hθ
    ((Drel_matchOut_le p p' α T hσpd).trans (h α σ hσ hσpd))

end StrongKDesign

end
