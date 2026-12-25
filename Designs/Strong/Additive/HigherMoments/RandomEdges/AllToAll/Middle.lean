import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.KCopies.Step8PairsBack.Reassembly
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Decay
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Ordinary
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MinCutLaw
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SmallSystems
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic

/-!
# The middle theorem for uniformly random pairs

Every sector `p + p' ≤ k` of `T ≥ 8 · 10¹² (1 + log q)² n k log(2k) log(2nk/θ)` independent gates on uniformly random
pairs has parallel error at most `θ`. On a small system, `n ≤ C_b log (2nk/θ)`, Hilbert–Schmidt contraction alone
suffices (`aFwdLe_smallN`). On a large one the gates are split into a two-copy seed, a block after which every harmonic
sector is within relative entropy `θ²/4` of Haar (`allToAll_Drel_ordinary`, `allToAll_qsec`), and `O(n log (k/θ))`
contracting gates (`harmonicReassembly`).

## Main results

* `parErrLe_iidLawW_of_harm`: harmonic sectors and a contraction give the parallel error, for any edge weights;
* `aFwdLe_allToAll_small`, `allToAll_seed`, `aFwdLe_allToAll_large`: small systems, the seed, the blocks of a large
  system;
* `allToAll_const_le`: the constants of the steps, at the path gap `γ = 1/5`, add up to at most `8 · 10¹² (1 + log q)²`;
* **`middleAllToAll`**.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q p p' : ℕ}

/-! ## The averaged channel as a mixture -/

theorem mixChan_schedWeight (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (T : ℕ) :
    mixChan p p' α (fun S : Fin T → Edge n => schedWeight w S) (fun S => List.ofFn S) =
      annChanW (q := q) p p' α w T := by
  refine LinearMap.ext fun X => ?_
  rw [annChanW_eq_sum]
  simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply]

theorem isMixWeight_sched {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsMixWeight fun S : Fin T → Edge n => schedWeight w S :=
  ⟨fun S => schedWeight_nonneg w hw0 S, sum_schedWeight w T hw1⟩

/-- A bound on the entropy of `Φ^T σ` for all regularised states `σ = mixId δ ρ`, `δ` small, holds at `ρ`. -/
theorem Drel_annChanW_le_of_mixId {α : Type} [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) {t δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α))
    (h : ∀ δ, 0 < δ → δ ≤ 1 → δ ≤ δ₀ →
      Rqc.Drel (annChanW p p' α w T (Rqc.mixId δ ρ)) (haarCE p p' α (annChanW p p' α w T (Rqc.mixId δ ρ))) ≤ t) :
    Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t := by
  have hcont : ContinuousWithinAt (fun σ => Rqc.Drel (annChanW p p' α w T σ)
      (haarCE p p' α (annChanW p p' α w T σ))) (Rqc.stateSet (PReg n q p p' × α)) ρ := by
    have h1 := continuousWithinAt_Drel_chanList (p := p) (p' := p') ([] : List (Edge n)) α
      (mem_stateSet_annChanW p p' α w hw0 hw1 T hρ)
    have h2 := (annChanW (q := q) p p' α w T).continuous_of_finiteDimensional
    have h3 := h1.comp h2.continuousWithinAt fun σ hσ => mem_stateSet_annChanW p p' α w hw0 hw1 T hσ
    simpa only [Function.comp_def, chanList_nil, LinearMap.id_apply] using h3
  have hmin : (0 : ℝ) < min 1 δ₀ := lt_min one_pos hδ₀
  refine le_of_tendsto (hcont.tendsto.comp (Rqc.tendsto_mixId hρ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  exact h δ hδ.1 (hδ.2.le.trans (min_le_left _ _)) (hδ.2.le.trans (min_le_right _ _))

/-- **The parallel error from the harmonic sectors.** `A` gates bring every harmonic sector `(p − j, p' − j)` within
relative entropy `θ²/4`, and `T₂` further gates contract the squared Hilbert–Schmidt norm off Haar by `c`,
`c k ≤ θ²`. -/
theorem parErrLe_iidLawW_of_harm {k A T₂ : ℕ} {c θ : ℝ} (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (hθ : 0 < θ) (hpk : p + p' ≤ k) (hc0 : 0 ≤ c) (hc : c * k ≤ θ ^ 2)
    (hcontr : ∀ (β : Type) [Fintype β] [DecidableEq β] (X : Matrix (PReg n q p p' × β) (PReg n q p p' × β) ℂ),
      hsN (annChanW p p' β w T₂ X - haarCE p p' β X) ≤ c * hsN X)
    (hharm : ∀ j a b : ℕ, a + j = p → b + j = p' →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (ρ : Matrix (PReg n q a b × β) (PReg n q a b × β) ℂ),
        ρ ∈ Rqc.stateSet (PReg n q a b × β) → harmProj n q a b β * ρ = ρ →
          Rqc.Drel (annChanW a b β w A ρ) (haarCE a b β (annChanW a b β w A ρ)) ≤ θ ^ 2 / 4) :
    ParErrLe (iidLawW n q w (A + T₂)) p p' θ := by
  intro α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  show (1 / 2 : ℝ) * ∑ o, |iidLawW n q w (A + T₂) (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ θ
  simp only [iidLawW_parProb, haarLaw_parProb]
  have h := harmonicReassembly n q p p' hq (Fin A → Edge n) (Fin T₂ → Edge n) (fun S => schedWeight w S)
    (fun S => List.ofFn S) (fun S => schedWeight w S) (fun S => List.ofFn S)
    (θ ^ 2 / 4) c (isMixWeight_sched hw0 hw1 A) (isMixWeight_sched hw0 hw1 T₂) (by positivity) hc0
    (fun j a b ha hb β _ _ ρ hρ' hh => by
      rw [mixChan_schedWeight]
      exact hharm j a b ha hb β ρ hρ' hh)
    (fun β _ _ X hX => by
      rw [mixChan_schedWeight]
      have h := hcontr β X
      rwa [hX, sub_zero] at h)
    α Ω t.ρ t.M hρ t.M_psd t.M_sum
  rw [mixChan_schedWeight, mixChan_schedWeight, ← annChanW_add] at h
  have h1 : Real.sqrt (θ ^ 2 / 4) = θ / 2 := by
    rw [show θ ^ 2 / 4 = (θ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (c * (min p p' : ℕ)) ≤ θ := by
    have hm : c * (min p p' : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p p' ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hc)).trans_eq (Real.sqrt_sq hθ.le)
  rw [h1] at h
  linarith

/-! ## The complete graph -/

theorem isEdgeConnected_top (hn : 2 ≤ n) : (⊤ : SimpleGraph (Fin n)).IsEdgeConnected (n - 1) := by
  refine me_isEdgeConnected fun S hS hS' => ?_
  have h1 : 1 ≤ S.card := Finset.card_pos.2 hS
  have h2 : S.card < n := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have h3 := card_bd_top S
  have h4 : ((n - 1 : ℕ) : ℝ) ≤ ((SetChain.bd (⊤ : SimpleGraph (Fin n)) S).card : ℝ) := by
    rw [h3, Nat.cast_sub (by omega), Nat.cast_one]
    have h1' : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
    have h2' : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast h2
    nlinarith only [h1', h2']
  exact_mod_cast h4

theorem reE_top_div (hn : 2 ≤ n) : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) / (n - 1 : ℕ) = n / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [reE_top, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

theorem connected_top (hn : 2 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

/-- `T ≥ (2n/γ²) log(k/θ²)` gates contract by `c` with `c k ≤ θ²`. -/
theorem allToAll_contr {k T : ℕ} {γ θ : ℝ} (hγ : 0 < γ) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ)
    (h1 : mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1) ≤ 1)
    (hT : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ T) :
    (1 - mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1)) ^ T * k ≤ θ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set g := mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1) with hg
  have hg2 : γ ^ 2 / (2 * n) ≤ g := by
    refine le_trans (le_of_eq ?_) (le_mlGap γ _ _)
    have hE : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin n)) := by exact_mod_cast reE_top_pos hn
    have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have h := reE_top_div hn
    rw [div_eq_div_iff hn1.ne' two_ne_zero] at h
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * γ ^ 2 * h
  have h2 : Real.log (k / θ ^ 2) ≤ g * T := by
    have h3 := mul_le_mul_of_nonneg_left hT (show 0 ≤ γ ^ 2 / (2 * n) by positivity)
    have e : γ ^ 2 / (2 * n) * (2 * n / γ ^ 2 * Real.log (k / θ ^ 2)) = Real.log (k / θ ^ 2) := by
      field_simp
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hg2 (Nat.cast_nonneg _))
  have h4 : (1 - g) ^ T ≤ Real.exp (-(g * T)) := by
    have h5 := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg g) T
    rwa [← Real.exp_nat_mul, show (T : ℝ) * -g = -(g * T) by ring] at h5
  have h6 : Real.exp (-(g * T)) ≤ θ ^ 2 / k := by
    refine (Real.exp_le_exp.2 (neg_le_neg h2)).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (1 - g) ^ T * k ≤ θ ^ 2 / k * k := mul_le_mul_of_nonneg_right (h4.trans h6) hk0.le
    _ = θ ^ 2 := div_mul_cancel₀ _ hk0.ne'

/-! ## Assembly -/

/-- **Small systems**, `n ≤ C_b log(2nk/θ)`: Hilbert–Schmidt contraction alone. -/
theorem aFwdLe_allToAll_small {k T : ℕ} {γ θ Cb : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hγ : 0 < γ)
    (hgap : PathGapGe q k γ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hCb0 : 0 ≤ Cb)
    (hsmall : (n : ℝ) ≤ Cb * Real.log (2 * n * k / θ))
    (hT : (16 * Real.log q + 8) / γ ^ 2 * (Cb + 1) * (n * (k * Real.log (2 * k) * Real.log (2 * n * k / θ))) ≤ T) :
    AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ := by
  obtain ⟨hΛ1, hL1, -, -⟩ := mw_logs hk hn hθ hθ2
  have hlq := log_nonneg_of_two_le hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  have hΛ0 : 0 ≤ Λ := by linarith
  set P : ℝ := n * (k * L * Λ) with hP
  set Cs : ℝ := (16 * Real.log q + 8) / γ ^ 2 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hsC0 : 0 ≤ Cs * (Cb + 1) := by positivity
  refine aFwdLe_smallN hq (by omega) hγ hgap hn (connected_top hn) (isEdgeConnected_top hn) (by omega) hθ
    (by linarith) (le_trans ?_ hT)
  rw [reE_top_div hn]
  have h1 : Real.log (1 / θ) ≤ Λ := by
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hθ.le)
    nlinarith
  have h2 : mlSmallC q k γ ≤ Cs * k := by
    unfold mlSmallC
    rw [hCs, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith only [hk', hlq]
  have h3 : (n : ℝ) / 2 * (n + Real.log (1 / θ)) ≤ n * ((Cb + 1) * Λ) := by
    have h4 : (n : ℝ) + Real.log (1 / θ) ≤ (Cb + 1) * Λ := by linarith
    have h5 : 0 ≤ (Cb + 1) * Λ := by positivity
    calc (n : ℝ) / 2 * (n + Real.log (1 / θ)) ≤ n / 2 * ((Cb + 1) * Λ) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ n * ((Cb + 1) * Λ) := mul_le_mul_of_nonneg_right (by linarith) h5
  have h6 : (k : ℝ) * (n * Λ) ≤ P := by
    have h7 : (k : ℝ) ≤ k * L := le_mul_of_one_le_right (by linarith) hL1
    have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ (n : ℝ) * Λ by positivity)
    refine h8.trans (le_of_eq ?_)
    rw [hP]
    ring
  calc mlSmallC q k γ * ((n : ℝ) / 2 * (n + Real.log (1 / θ)))
      ≤ Cs * k * (n * ((Cb + 1) * Λ)) := by
        refine mul_le_mul h2 h3 (mul_nonneg (by linarith) (add_nonneg (by linarith) ?_)) (by positivity)
        exact Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
    _ = Cs * (Cb + 1) * (k * (n * Λ)) := by ring
    _ ≤ Cs * (Cb + 1) * P := mul_le_mul_of_nonneg_left h6 hsC0

/-- Logarithms that are used for the numbers of gates. -/
theorem allToAll_logs {k : ℕ} {θ : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (2 * n) ≤ Real.log (2 * n * k / θ) ∧
      Real.log (2 * n * k / (θ ^ 2 / 4 / n)) ≤ 3 * Real.log (2 * n * k / θ) ∧
      Real.log (k / θ ^ 2) ≤ 2 * Real.log (2 * n * k / θ) := by
  obtain ⟨-, -, -, hΛt⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hXθ : 2 * (n : ℝ) * k ≤ 2 * n * k / θ := by
    rw [le_div_iff₀ hθ]
    exact mul_le_of_le_one_right (by positivity) hθ1
  have hlog2n : Real.log (2 * n) ≤ Real.log (2 * n * k / θ) := by
    refine Real.log_le_log (by positivity) (le_trans ?_ hXθ)
    nlinarith
  have hlogn : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  refine ⟨hlog2n, ?_, ?_⟩
  · have e : 2 * n * k / (θ ^ 2 / 4 / n) = 2 * n * k / (θ ^ 2 / 4) * n := by field_simp
    rw [e, Real.log_mul (by positivity) hn0.ne']
    linarith
  · have h : (k : ℝ) / θ ^ 2 ≤ (2 * n * k / θ) ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (k : ℝ) ≤ 2 * n * k := by nlinarith
      nlinarith
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'

/-- **The seed**: `34 (1 + 2 C log q) n Λ + 1` gates have `(1,1)` error `q^{−2l}` if `l ≤ C Λ`, `log(2n) ≤ Λ`. -/
theorem allToAll_seed {l : ℕ} {C Λ : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hlog2n : Real.log (2 * n) ≤ Λ) (hl : (l : ℝ) ≤ C * Λ) :
    ∃ a : ℕ, (a : ℝ) ≤ 34 * (1 + 2 * C * Real.log q) * (n * Λ) + 1 ∧
      ParErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) a) 1 1 (1 / (q : ℝ) ^ (2 * l)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq := log_nonneg_of_two_le hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set η : ℝ := 1 / (q : ℝ) ^ (2 * l) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  refine ⟨reT2 n q (reE (⊤ : SimpleGraph (Fin n))) ((n : ℝ) / 2) η, ?_,
    (k2_iidLawW_reW hq hn (by positivity) (connected_top hn) (me_expansion_top n) hη0 hη1 le_rfl).2⟩
  have e1 : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) / ((n : ℝ) / 2) = n - 1 := by
    rw [reE_top]
    field_simp
  have e2 : Real.log (2 * n / η) = Real.log (2 * n) + 2 * l * Real.log q := by
    rw [hη, div_div_eq_mul_div, div_one, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have h1 : Real.log (2 * n / η) ≤ (1 + 2 * C * Real.log q) * Λ := by
    have h2 := mul_le_mul_of_nonneg_right hl hlq
    rw [e2]
    linarith
  have h0 : 0 ≤ Real.log (2 * n / η) := by
    rw [e2]
    have : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    positivity
  have h3 : 34 * ((reE (⊤ : SimpleGraph (Fin n)) : ℝ) / ((n : ℝ) / 2)) * Real.log (2 * n / η) ≤
      34 * (1 + 2 * C * Real.log q) * (n * Λ) := by
    rw [e1]
    calc 34 * ((n : ℝ) - 1) * Real.log (2 * n / η) ≤ 34 * n * ((1 + 2 * C * Real.log q) * Λ) :=
          mul_le_mul (by linarith) h1 h0 (by positivity)
      _ = 34 * (1 + 2 * C * Real.log q) * (n * Λ) := by ring
  have h4 : (reT2 n q (reE (⊤ : SimpleGraph (Fin n))) ((n : ℝ) / 2) η : ℝ) ≤
      34 * ((reE (⊤ : SimpleGraph (Fin n)) : ℝ) / ((n : ℝ) / 2)) * Real.log (2 * n / η) + 1 := by
    unfold reT2
    refine (Nat.ceil_lt_add_one (mul_nonneg ?_ h0)).le
    rw [e1]
    linarith
  exact h4.trans (by linarith)

/-- **Large systems**: a seed of `a` gates, `N` gates for the harmonic sectors at entropy `θ²/4`, `T₂` contracting
gates. -/
theorem aFwdLe_allToAll_large {k a N T₂ : ℕ} {γ θ : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hγ : 0 < γ)
    (hgap : PathGapGe q k γ) (hθ : 0 < θ) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ (θ ^ 2 / 4 / n) ≤ n)
    (hseed : ParErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) a) 1 1
      (1 / (q : ℝ) ^ (2 * mqL n q k γ (θ ^ 2 / 4 / n))))
    (hN : n * mqN n q k γ (θ ^ 2 / 4 / n) ≤ N)
    (hord : ∀ T, N ≤ T → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
      ∀ (α : Type) [Fintype α] [DecidableEq α]
        (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
          Rqc.Drel (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)
            (haarCE p p' α (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)) ≤ θ ^ 2 / 4)
    (hT₂ : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ T₂) :
    AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) (a + N + T₂)) k θ := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hconn := connected_top hn
  have hec := isEdgeConnected_top hn
  have hw0 := reW_nonneg (⊤ : SimpleGraph (Fin n))
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := sum_reW (reE_top_pos hn)
  have ht : 0 < θ ^ 2 / 4 := by positivity
  set t : ℝ := θ ^ 2 / 4 with htdef
  have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hγ hgap hn hconn hec
  intro p p' hpk
  rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    refine parErrLe_iidLawW_of_Drel _ hw0 hw1 _ 0 0 hθ.le fun α _ _ ρ hρ hpd => ?_
    have h := Drel_haarCE_le_index_n 0 0 α hq1 (posDef_annChanW 0 0 α _ hw0 hw1 (a + N + T₂) hpd)
      (by rw [trace_annChanW 0 0 α _ hw1]; exact hρ.2)
    refine h.trans (le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ 2 * θ ^ 2 by positivity))
    norm_num
  · refine parErrLe_iidLawW_of_harm hq1 hw0 hw1 hθ hpk (pow_nonneg (sub_nonneg.2 hg1) T₂)
      (allToAll_contr hγ (by omega) hn hθ hg1 hT₂)
      (fun β _ _ X => hsN_annChanW_sub_haarCE_le hq hγ hgap hr hpk hn hconn hec β T₂ X)
      fun j x y hx hy α _ _ ρ hρ hharm => ?_
    rw [← htdef]
    have hxy : x + y ≤ k := by omega
    by_cases h : x = 0 ∨ y = 0
    · refine Drel_annChanW_le_of_mixId hw0 hw1 _ one_pos hρ fun δ hδ0 hδ1 _ => ?_
      have hpd : (Rqc.mixId δ ρ).PosDef := Rqc.posDef_mixId hρ.1 hρ.2 hδ0 hδ1
      have hst : Rqc.mixId δ ρ ∈ Rqc.stateSet (PReg n q x y × α) :=
        ⟨hpd.posSemidef, Rqc.re_trace_mixId hρ.2 δ⟩
      rcases Nat.eq_zero_or_pos (x + y) with h0 | hr'
      · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
        have h := Drel_haarCE_le_index_n 0 0 α hq1 (posDef_annChanW 0 0 α _ hw0 hw1 (a + N) hpd)
          (by rw [trace_annChanW 0 0 α _ hw1]; exact hst.2)
        refine h.trans (le_trans (le_of_eq ?_) ht.le)
        norm_num
      · exact hord (a + N) (by omega) x y h hr' hxy α _ hst hpd
    · obtain ⟨r, rfl⟩ : ∃ r, x = r + 1 := ⟨x - 1, by omega⟩
      obtain ⟨r', rfl⟩ : ∃ r', y = r' + 1 := ⟨y - 1, by omega⟩
      have hδ₀ : (0 : ℝ) < 1 / (2 * (q : ℝ) ^ (2 * mqL n q k γ (t / n))) := by positivity
      refine Drel_annChanW_le_of_mixId hw0 hw1 _ hδ₀ hρ fun δ hδ0 hδ1 hδ => ?_
      exact allToAll_qsec hq hk hγ hgap hxy ht hB3 hLn hseed hρ hharm hδ0 hδ1 hδ hN

/-- **The constants of the steps at `γ = 1/5`**: small systems, ordinary sectors, mixed sectors (`mqCN`), seed,
contracting gates and rounding. The bound used for the mixed sectors is `6.15 · 10¹² (1 + log q)²`; all other terms
together are less than `10⁹ (1 + log q)²`. -/
theorem allToAll_const_le (hq : 2 ≤ q) :
    (16 * Real.log q + 8) / (1 / 5) ^ 2 * (36 + 3 * mqCL q (1 / 5) + 1) +
        (2 * allToAllOrdC q (1 / 5) + 3 * mqCN q (1 / 5) + 34 * (1 + 6 * mqCL q (1 / 5) * Real.log q) +
          4 / (1 / 5) ^ 2 + 2) ≤
      8 * 10 ^ 12 * (1 + Real.log q) ^ 2 := by
  have hx := log_nonneg_of_two_le hq
  have hL0 := mqCL_pos hq (1 / 5)
  obtain ⟨hL, hN⟩ := mqC_fifth hq
  have hS := staticC_fifth hq
  unfold allToAllOrdC
  set x := Real.log q
  have hsq : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have h1 : (16 * x + 8) / (1 / 5) ^ 2 * (36 + 3 * mqCL q (1 / 5) + 1) ≤ 400 * (1 + x) * (6037 * (1 + x)) := by
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h2 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 1 + x by linarith)
  have h3 : mqCL q (1 / 5) * x ≤ 2000 * (1 + x) * (1 + x) := mul_le_mul hL (by linarith) hx (by positivity)
  have e : (4 : ℝ) / (1 / 5) ^ 2 = 100 := by norm_num
  rw [e]
  linarith only [h1, h2, h3, hN, hsq, hx]

/-- **The middle theorem for uniformly random pairs, `8 · 10¹² (1 + log q)² n k log(2k) log(2nk/θ)` gates.** -/
theorem middleAllToAll {k T : ℕ} {θ : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hT : 8 * 10 ^ 12 * (1 + Real.log q) ^ 2 * n * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ≤ T) :
    AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ := by
  have hgap : PathGapGe q k (1 / 5) := (pathGapGe_value hq k).mono (one_fifth_le_pathGapGe_value hq)
  have hCle := allToAll_const_le hq
  have hγ : (0 : ℝ) < 1 / 5 := by norm_num
  generalize (1 / 5 : ℝ) = γ at hgap hCle hγ
  have hlq : 0 ≤ Real.log q := log_nonneg_of_two_le hq
  have H₁ := allToAll_Drel_ordinary q γ hq hγ
  have H₂ := fun (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) => mq_bounds γ hq hk (by omega : 1 ≤ n) ht ht1
  have hC₁ := allToAllOrdC_pos hq γ
  have hC₂ := mqCL_pos hq γ
  have hC₂' := mqCN_pos hq γ
  set C₁ := allToAllOrdC q γ
  set C₂ := mqCL q γ
  set C₂' := mqCN q γ
  set Cb : ℝ := 36 + 3 * C₂ with hCb
  set Cs : ℝ := (16 * Real.log q + 8) / γ ^ 2 with hCs
  set Ca : ℝ := 34 * (1 + 6 * C₂ * Real.log q) with hCa
  have hCb0 : 0 < Cb := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  have hCa0 : 0 ≤ Ca := by positivity
  set C : ℝ := Cs * (Cb + 1) + (2 * C₁ + 3 * C₂' + Ca + 4 / γ ^ 2 + 2) with hC
  have hγ2 : 0 ≤ 4 / γ ^ 2 := by positivity
  have hsC0 : 0 ≤ Cs * (Cb + 1) := by positivity
  obtain ⟨hΛ1, hL1, hLΛ, hΛt⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  have hΛ0 : 0 ≤ Λ := by linarith
  have hL0 : 0 ≤ L := by linarith
  set P : ℝ := n * (k * L * Λ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hkL : (1 : ℝ) ≤ k * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hnΛP : n * Λ ≤ P := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΛ0 hkL) (by linarith)
  have hP1 : 1 ≤ P := le_trans (one_le_mul_of_one_le_of_one_le (by linarith) hΛ1) hnΛP
  have hTP : C * P ≤ T := (mul_le_mul_of_nonneg_right hCle hP0).trans (le_trans (le_of_eq (by rw [hP]; ring)) hT)
  rcases le_or_gt (n : ℝ) (Cb * Λ) with hsmall | hlarge
  · -- small systems
    refine aFwdLe_allToAll_small hq hk hn hγ hgap hθ hθ2 hCb0.le hsmall (le_trans ?_ hTP)
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hP0
  · -- large systems
    have ht : 0 < θ ^ 2 / 4 := by positivity
    have ht1 : θ ^ 2 / 4 ≤ 1 := by nlinarith
    set t : ℝ := θ ^ 2 / 4 with htdef
    have hn0 : (0 : ℝ) < n := by linarith
    have htn : 0 < t / n := div_pos ht hn0
    have htn1 : t / n ≤ 1 := (div_le_self ht.le (by linarith)).trans ht1
    obtain ⟨hlog2n, hΛtn, hlogkθ⟩ := allToAll_logs hk hn hθ hθ2
    rw [← hΛ, ← htdef] at hΛtn
    obtain ⟨hB, hLc, hNq⟩ := H₂ (t / n) htn htn1
    have hC2Λ : 0 ≤ C₂ * Λ := mul_nonneg hC₂.le hΛ0
    have hbig : (36 + 3 * C₂) * Λ ≤ n := hlarge.le
    have hn1 : 36 * L ≤ n := by linarith
    have hB3 : 3 * mqB q k γ ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hLΛ hC₂.le
      have h2 : (3 : ℝ) * mqB q k γ ≤ n := by linarith
      exact_mod_cast h2
    have hLc2 : (mqL n q k γ (t / n) : ℝ) ≤ 3 * C₂ * Λ := by
      have := mul_le_mul_of_nonneg_left hΛtn hC₂.le
      linarith
    have hLn : mqL n q k γ (t / n) ≤ n := by
      have h : (mqL n q k γ (t / n) : ℝ) ≤ n := by linarith
      exact_mod_cast h
    obtain ⟨N₀, hN₀, hord⟩ := H₁ k n t hk hn ht ht1 hgap hn1
    obtain ⟨a, haR, hseed⟩ := allToAll_seed (q := q) hq hn hlog2n hLc2
    have haP : (a : ℝ) ≤ Ca * P + 1 := by
      have h5 := mul_le_mul_of_nonneg_left hnΛP hCa0
      rw [hCa] at h5 ⊢
      linarith
    -- the numbers of gates
    set N₁ := max N₀ (n * mqN n q k γ (t / n)) with hN₁
    have hN1R : (N₁ : ℝ) ≤ (2 * C₁ + 3 * C₂') * P := by
      have h1 : (N₁ : ℝ) ≤ N₀ + n * mqN n q k γ (t / n) := by
        have : N₁ ≤ N₀ + n * mqN n q k γ (t / n) := by omega
        exact_mod_cast this
      have h2 : (N₀ : ℝ) ≤ 2 * C₁ * P := by
        have h3 := mul_le_mul_of_nonneg_left hΛt (show 0 ≤ C₁ * n * k * L by positivity)
        refine hN₀.trans (h3.trans (le_of_eq ?_))
        rw [hP]
        ring
      have h4 : (n : ℝ) * mqN n q k γ (t / n) ≤ 3 * C₂' * P := by
        have h5 := mul_le_mul_of_nonneg_left hΛtn (show 0 ≤ C₂' * k * L by positivity)
        have h6 := mul_le_mul_of_nonneg_left (hNq.trans h5) hn0.le
        refine h6.trans (le_of_eq ?_)
        rw [hP]
        ring
      linarith
    have hlogk : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ 4 / γ ^ 2 * P := by
      calc 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ 2 * n / γ ^ 2 * (2 * Λ) :=
            mul_le_mul_of_nonneg_left hlogkθ (by positivity)
        _ = 4 / γ ^ 2 * (n * Λ) := by ring
        _ ≤ 4 / γ ^ 2 * P := mul_le_mul_of_nonneg_left hnΛP hγ2
    have hCP : (a : ℝ) + N₁ + 4 / γ ^ 2 * P ≤ T := by
      refine le_trans ?_ hTP
      have h1 : 0 ≤ Cs * (Cb + 1) * P := mul_nonneg hsC0 hP0
      have e : C * P = Cs * (Cb + 1) * P + (2 * C₁ + 3 * C₂') * P + Ca * P + 4 / γ ^ 2 * P + 2 * P := by
        rw [hC]
        ring
      rw [e]
      linarith
    have haN : a + N₁ ≤ T := by
      have h1 : 0 ≤ 4 / γ ^ 2 * P := mul_nonneg hγ2 hP0
      have h2 : ((a + N₁ : ℕ) : ℝ) ≤ T := by
        push_cast
        linarith
      exact_mod_cast h2
    obtain ⟨T₂, rfl⟩ : ∃ T₂, T = a + N₁ + T₂ := ⟨T - (a + N₁), by omega⟩
    have hT₂ : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ T₂ := by
      push_cast at hCP
      linarith
    exact aFwdLe_allToAll_large hq hk hn hγ hgap hθ hB3 hLn hseed (le_max_right _ _)
      (fun T hT' => hord T ((le_max_left _ _).trans hT')) hT₂

end StrongKDesign

end
