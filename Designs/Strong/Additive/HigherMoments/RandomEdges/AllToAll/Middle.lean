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

Every sector `p + p' ≤ k` of `T ≥ 2.4 · 10⁶ (1 + log q)² n k log(2k) log(2nk/θ)` independent gates on uniformly random
pairs has parallel error at most `θ`. On a small system, `n ≤ C_b log (2nk/θ)`, Hilbert–Schmidt contraction alone
suffices (`aFwdLe_smallN`). On a large one the gates are split into a two-copy seed, a block after which every harmonic
sector is within relative entropy `θ²/4` of Haar (`allToAll_Drel_ordinary`, `allToAll_qsec`), and `O(n log (k/θ))`
contracting gates (`harmonicReassembly`).

## Main results

* `parErrLe_iidLawW_of_harm`: harmonic sectors and a contraction give the parallel error, for any edge weights;
* `aFwdLe_allToAll_small`, `allToAll_seed`: small systems and the seed;
* **`aFwdLe_allToAll_of_static`**: large systems, for every constant `c` with `StaticLe n q k B c`; the leading term is
  `(11/5) c n log n` gates;
* `mqB_fifth_le`: the block length at the path gap `1/5` is at most `108 log(2k)`, for every `q`;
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

/-- **The seed**: `34 n (log(2n) + 2 l log q) + 1` gates have `(1,1)` error `q^{−2l}`. -/
theorem allToAll_seed (l : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    ∃ a : ℕ, (a : ℝ) ≤ 34 * (n * (Real.log (2 * n) + 2 * l * Real.log q)) + 1 ∧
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
  have h0 : 0 ≤ Real.log (2 * n) + 2 * l * Real.log q := by
    have : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    positivity
  unfold reT2
  rw [e1, e2]
  refine (Nat.ceil_lt_add_one (mul_nonneg (by linarith) h0)).le.trans ?_
  linarith

/-- **Large systems**: let `c` be a constant with `StaticLe n q k B c`, `B = mqB q k γ`. Then a seed, `(11/5) c n
log(4 n rsBk / θ²)` gates for the harmonic sectors and `O(n log(k/θ))` contracting gates have parallel error `θ` in
every sector `p + p' ≤ k`. -/
theorem aFwdLe_allToAll_of_static {k T : ℕ} {γ θ c : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ)
    (hgap : PathGapGe q k γ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB3 : 3 * mqB q k γ ≤ n) (hLn : mqL n q k γ (θ ^ 2 / 4) ≤ n)
    (hc : 20 ≤ c) (hstat : StaticLe n q k (mqB q k γ) c)
    (hT : 11 / 5 * c * n * Real.log (n * rsBk q k / (θ ^ 2 / 4)) +
      34 * (n * (Real.log (2 * n) + 2 * mqL n q k γ (θ ^ 2 / 4) * Real.log q)) +
        2 * n / γ ^ 2 * Real.log (k / θ ^ 2) + 2 ≤ T) :
    AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ := by
  have hB5 := five_le_mqB q k γ
  have hn : 2 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hlq := log_nonneg_of_two_le hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (15 : ℝ) ≤ n := by exact_mod_cast (show 15 ≤ n by omega)
  have hbk := two_le_rsBk hq k
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
  have ht : 0 < θ ^ 2 / 4 := by positivity
  set t : ℝ := θ ^ 2 / 4 with htdef
  have ht1 : t ≤ 1 := by linarith
  -- the three parts of the circuit
  have hnR : (1 : ℝ) ≤ n * rsBk q k / t := by
    rw [le_div_iff₀ ht]
    linarith [mul_le_mul hn' hbk (by norm_num) (by linarith)]
  have hl0 := Real.log_nonneg hnR
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨a, haR, hseed⟩ := allToAll_seed (q := q) (mqL n q k γ t) hq hn
  set N := ⌈11 / 5 * c * n * Real.log (n * rsBk q k / t)⌉₊ with hNdef
  have hN : 11 / 5 * c * n * Real.log (n * rsBk q k / t) ≤ N := Nat.le_ceil _
  have hN' : (N : ℝ) ≤ 11 / 5 * c * n * Real.log (n * rsBk q k / t) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hlogk : 0 ≤ 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨T₂, rfl⟩ : ∃ T₂, T = a + N + T₂ := by
    have h : ((a + N : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith
    exact ⟨T - (a + N), by have : a + N ≤ T := by exact_mod_cast h
                           omega⟩
  have hT₂ : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ T₂ := by
    push_cast at hT
    linarith
  have hord : (1 + 2 * c * n) * Real.log (2 * n * k * Real.log q / t) ≤ ((a + N : ℕ) : ℝ) := by
    have hlq0 : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have h1 : Real.log (2 * n * k * Real.log q / t) ≤ Real.log (n * rsBk q k / t) := by
      refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ ht.le)
      have h2 : 2 * (k * Real.log q) ≤ rsBk q k := by
        unfold rsBk rsB0 rsR
        have : 0 ≤ (k : ℝ) * Real.log q := by positivity
        linarith
      linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n by linarith)]
    have h3 : 1 + 2 * c * n ≤ 11 / 5 * c * n := by
      linarith [mul_le_mul hc hn' (by norm_num) hc0]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * c * n by positivity),
      mul_le_mul_of_nonneg_right h3 hl0, Nat.cast_nonneg (α := ℝ) a]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hconn := connected_top hn
  have hec := isEdgeConnected_top hn
  have hw0 := reW_nonneg (⊤ : SimpleGraph (Fin n))
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := sum_reW (reE_top_pos hn)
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
      · exact allToAll_Drel_ordinary hq (by omega) (pfW_le_mqB q k γ) hB3 hc0 hstat ht hord h hr' hxy α hst.2 hpd
    · obtain ⟨r, rfl⟩ : ∃ r, x = r + 1 := ⟨x - 1, by omega⟩
      obtain ⟨r', rfl⟩ : ∃ r', y = r' + 1 := ⟨y - 1, by omega⟩
      have hδ₀ : (0 : ℝ) < 1 / (2 * (q : ℝ) ^ (2 * mqL n q k γ t)) := by positivity
      refine Drel_annChanW_le_of_mixId hw0 hw1 _ hδ₀ hρ fun δ hδ0 hδ1 hδ => ?_
      exact allToAll_qsec hq hk hγ hgap hxy ht ht1 hB3 hLn hc hstat hseed hρ hharm hδ0 hδ1 hδ hN

/-- The block length at the path gap `1/5` is at most `108 log(2k)`, for every `q`. -/
theorem mqB_fifth_le {k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : (mqB q k (1 / 5) : ℝ) ≤ 108 * Real.log (2 * k) := by
  have hl2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK1 := one_le_mqK hq (1 / 5)
  have hK0 : (0 : ℝ) < mqK q (1 / 5) := by exact_mod_cast hK1
  have e2k : Real.log (2 * k) = Real.log 2 + Real.log k := Real.log_mul (by norm_num) hk0.ne'
  have hpf := pfW_le_twelve_log hq hk
  unfold mqB
  rw [Nat.cast_max]
  refine max_le (hpf.trans (by linarith)) ?_
  have hK : Real.log (mqK q (1 / 5)) ≤ 142 * Real.log 2 + 3 * Real.log q := by
    have h1 : 1 ≤ √(1 + Real.log q) := Real.one_le_sqrt.2 (by linarith)
    have h := log_mqK_fifth hq h1 (Real.sq_sqrt (by linarith)).symm
    rw [Real.log_sqrt (by linarith)] at h
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log q by linarith)]
  rw [← Real.natCeil_logb_natCast]
  have hb : Real.logb q ((mqK q (1 / 5) * k ^ 3 : ℕ) : ℝ) ≤ 145 + 5 * Real.log k := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    push_cast
    rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left hlq (show 0 ≤ 142 + 5 * Real.log k by linarith)
    have h2 := mul_le_mul_of_nonneg_left hl2.le (show 0 ≤ Real.log k by linarith)
    push_cast
    linarith
  have h0 : 0 ≤ Real.logb q ((mqK q (1 / 5) * k ^ 3 : ℕ) : ℝ) := by
    refine Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q)) ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero 3 (by omega)))
  have := Nat.ceil_lt_add_one h0
  linarith

/-- **The middle theorem for uniformly random pairs, `2.4 · 10⁶ (1 + log q)² n k log(2k) log(2nk/θ)` gates.** -/
theorem middleAllToAll {k T : ℕ} {θ : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hT : 24 * 10 ^ 5 * (1 + Real.log q) ^ 2 * n * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ≤ T) :
    AFwdLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ := by
  have hgap : PathGapGe q k (1 / 5) := (pathGapGe_value hq k).mono (one_fifth_le_pathGapGe_value hq)
  have hx : 0 ≤ Real.log q := log_nonneg_of_two_le hq
  have hCL := (mqC_fifth hq).1
  have hCL0 := mqCL_pos hq (1 / 5)
  have hB := mqB_fifth_le hq hk
  obtain ⟨hΛ1, hL1, hLΛ, hΛt⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h8 : (8 : ℝ) ≤ 2 * n * k / θ := by
    rw [le_div_iff₀ hθ]
    linarith [mul_le_mul hn' hk' (by norm_num) hn0.le]
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  set s := 1 + Real.log q with hs
  have hs1 : 1 ≤ s := by linarith
  have hs2 : s ≤ s ^ 2 := le_self_pow₀ hs1 two_ne_zero
  have hΛ2 : 2 ≤ Λ := by
    have h := Real.log_le_log (by norm_num) h8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    have := Real.log_two_gt_d9
    push_cast at h
    linarith
  have hkL : 2 ≤ (k : ℝ) * L := by linarith [mul_le_mul hk' hL1 zero_le_one (by linarith)]
  set P : ℝ := n * (k * L * Λ) with hP
  have hnΛP : 2 * (n * Λ) ≤ P := by
    have h := mul_le_mul_of_nonneg_right hkL (show 0 ≤ n * Λ by positivity)
    rw [hP]
    linarith
  have hnΛ : 4 ≤ n * Λ := by linarith [mul_le_mul hn' hΛ2 (by norm_num) hn0.le]
  have hs2P := mul_le_mul_of_nonneg_left hnΛP (show 0 ≤ s ^ 2 by positivity)
  have hs2n := mul_le_mul_of_nonneg_right (hs1.trans hs2) (show 0 ≤ n * Λ by positivity)
  have hTP : 24 * 10 ^ 5 * (s ^ 2 * P) ≤ T := le_trans (le_of_eq (by rw [hP]; ring)) hT
  rcases le_or_gt (n : ℝ) (3 * mqCL q (1 / 5) * Λ) with hsmall | hlarge
  · -- small systems
    refine aFwdLe_allToAll_small hq hk hn (by norm_num) hgap hθ hθ2 (by positivity) hsmall (le_trans ?_ hTP)
    have h1 : (16 * Real.log q + 8) / (1 / 5) ^ 2 * (3 * mqCL q (1 / 5) + 1) ≤ (400 * s - 200) * (6000 * s + 1) := by
      refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    refine (mul_le_mul_of_nonneg_right (h1.trans (?_ : _ ≤ 24 * 10 ^ 5 * s ^ 2)) (show 0 ≤ P by positivity)).trans
      (le_of_eq (by ring))
    linarith only [hs1]
  · -- large systems
    have ht : 0 < θ ^ 2 / 4 := by positivity
    have ht1 : θ ^ 2 / 4 ≤ 1 := by nlinarith
    obtain ⟨hBL, hLc, -⟩ := mq_bounds (1 / 5) hq hk (by omega : 1 ≤ n) ht ht1
    have hLc2 : (mqL n q k (1 / 5) (θ ^ 2 / 4) : ℝ) ≤ 2 * mqCL q (1 / 5) * Λ := by
      linarith [mul_le_mul_of_nonneg_left hΛt hCL0.le]
    have hB3 : 3 * mqB q k (1 / 5) ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hLΛ hCL0.le
      have h2 : (3 : ℝ) * mqB q k (1 / 5) ≤ n := by linarith
      exact_mod_cast h2
    have hLn : mqL n q k (1 / 5) (θ ^ 2 / 4) ≤ n := by
      have h : (mqL n q k (1 / 5) (θ ^ 2 / 4) : ℝ) ≤ n := by
        linarith [mul_pos hCL0 (show 0 < Λ by linarith)]
      exact_mod_cast h
    have hB5 : (5 : ℝ) ≤ mqB q k (1 / 5) := by exact_mod_cast five_le_mqB q k (1 / 5)
    set B : ℝ := ((mqB q k (1 / 5) : ℕ) : ℝ) with hBd
    set c := 3 * lcC q k (1 / 5) (3 * mqB q k (1 / 5)) with hcd
    have hl4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have ecd : c = 3 * (5 * (4 * Real.log 2 + 12 * (k * B) * Real.log q) + 4) := by
      rw [hcd, lcC, hl4, hBd]
      push_cast
      ring
    have hc : 20 ≤ c := by
      have h1 : 0 ≤ k * B * Real.log q := by positivity
      linarith [Real.log_two_gt_d9]
    have hcle : c ≤ 19440 * (s * (k * L)) := by
      have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ (k : ℝ) * s by positivity)
      have h2 := mul_le_mul hk' hB5 (by norm_num) (by linarith)
      have e : k * B * Real.log q = k * s * B - k * B := by rw [hs]; ring
      linarith [Real.log_two_lt_d9]
    refine aFwdLe_allToAll_of_static hq hk (by norm_num) hgap hθ (by linarith) hB3 hLn hc
      (staticLe_lcC (by omega) (by norm_num) hgap (by linarith [five_le_mqB q k (1 / 5)]) hB3) (le_trans ?_ hTP)
    -- the logarithm of the decaying part
    have hlog : Real.log (n * rsBk q k / (θ ^ 2 / 4)) ≤ 37 * (s * Λ) := by
      have hbk := two_le_rsBk hq k
      have h1 : n * rsBk q k / (θ ^ 2 / 4) ≤ 2 ^ 100 * s * (2 * n * k / (θ ^ 2 / 4)) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right ht]
        have h2 := mul_le_mul_of_nonneg_left (rsBk_le hq hk) hn0.le
        have h3 : 0 ≤ (n : ℝ) * k * s := by positivity
        linarith
      have h2 := Real.log_le_log (div_pos (mul_pos hn0 (by linarith)) ht) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      have h4 := Real.log_two_lt_d9
      have h5 := mul_le_mul_of_nonneg_left hΛ2 (show 0 ≤ s by linarith)
      have h6 := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ Λ by linarith)
      push_cast at h2
      linarith
    have h1 : 11 / 5 * c * n * Real.log (n * rsBk q k / (θ ^ 2 / 4)) ≤ 16 * 10 ^ 5 * (s ^ 2 * P) := by
      have h2 := mul_le_mul hcle hlog (Real.log_nonneg ?_) (by positivity)
      · have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 11 / 5 * (n : ℝ) by positivity)
        have e : 11 / 5 * (n : ℝ) * (19440 * (s * (k * L)) * (37 * (s * Λ))) = 1582416 * (s ^ 2 * P) := by
          rw [hP]; ring
        rw [e] at h3
        have : 0 ≤ s ^ 2 * P := by positivity
        linarith
      · rw [le_div_iff₀ ht]
        linarith [mul_le_mul hn' (two_le_rsBk hq k) (by norm_num) hn0.le]
    have h2 : (n : ℝ) * (Real.log (2 * n) + 2 * mqL n q k (1 / 5) (θ ^ 2 / 4) * Real.log q) ≤
        8001 * (s ^ 2 * (n * Λ)) := by
      have h3 : Real.log (2 * n) ≤ Λ := by
        refine Real.log_le_log (by positivity) ?_
        rw [le_div_iff₀ hθ]
        have h4 := mul_le_mul_of_nonneg_left (show θ ≤ k by linarith) (show (0 : ℝ) ≤ 2 * n by positivity)
        linarith
      have h4 : (mqL n q k (1 / 5) (θ ^ 2 / 4) : ℝ) * Real.log q ≤ 4000 * s * Λ * s :=
        mul_le_mul (hLc2.trans (by linarith [mul_le_mul_of_nonneg_right hCL (show 0 ≤ Λ by linarith)])) (by linarith)
          hx (by positivity)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left h4 zero_le_two)) hn0.le
      linarith
    have h3 : 2 * n / (1 / 5) ^ 2 * Real.log (k / θ ^ 2) ≤ 100 * (n * Λ) := by
      have h4 : Real.log (k / θ ^ 2) ≤ 2 * Λ := by
        refine le_trans (Real.log_le_log (by positivity) ?_) hΛt
        rw [div_le_div_iff₀ (by positivity) ht]
        have h5 : (0 : ℝ) ≤ k * θ ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_right hn' h5]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 50 * (n : ℝ) by positivity)
      have e : 2 * (n : ℝ) / (1 / 5) ^ 2 = 50 * n := by ring
      rw [e]
      linarith
    linarith

end StrongKDesign

end
