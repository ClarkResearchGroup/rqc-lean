import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MixedChannel
import Misc.Designs.Sharpenings.PairsLargeK.Decay
import Misc.Designs.Sharpenings.PairsLargeK.Ordinary
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MinCutLaw
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SmallSystems
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic

/-!
# Parallel error of many uniformly random pairs

The gates are split into three parts: a two-copy seed; a part after which every harmonic sector is within relative entropy
`θ²/4` of Haar (`allToAll_Drel_ordinary`, `allToAll_qsec`); and `O(n log (k/θ))` contracting gates (`harmonicReassembly`).

## Main results

* `parErrLe_iidLawW_of_harm`: harmonic sectors and a contraction give the parallel error, for any edge weights;
* `le_mlGap_top`, `allToAll_contr`, `allToAll_seed`: the gap of the complete graph, the contracting gates and the seed;
* **`aFwdLe_allToAll_of_static`**: the parallel error in every sector `p + p' ≤ k`, for every constant `c` with
  `StaticLe n q k B c`; the leading term is `(11/5) c n log n` gates.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q p p' : ℕ}

/-! ## The averaged channel as a mixture -/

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

/-- The Hilbert–Schmidt gap of the complete graph is at least `γ²/(2n)`. -/
theorem le_mlGap_top (hn : 2 ≤ n) (γ : ℝ) : γ ^ 2 / (2 * n) ≤ mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine le_trans (le_of_eq ?_) (le_mlGap γ _ _)
  have hE : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin n)) := by exact_mod_cast reE_top_pos hn
  have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h := reE_top_div hn
  rw [div_eq_div_iff hn1.ne' two_ne_zero] at h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * γ ^ 2 * h

/-- `T ≥ (2n/γ²) log(k/θ²)` gates contract by `c` with `c k ≤ θ²`. -/
theorem allToAll_contr {k T : ℕ} {γ θ : ℝ} (hγ : 0 < γ) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ)
    (h1 : mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1) ≤ 1)
    (hT : 2 * n / γ ^ 2 * Real.log (k / θ ^ 2) ≤ T) :
    (1 - mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1)) ^ T * k ≤ θ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set g := mlGap γ (reE (⊤ : SimpleGraph (Fin n))) (n - 1) with hg
  have hg2 : γ ^ 2 / (2 * n) ≤ g := le_mlGap_top hn γ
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

end StrongKDesign

end
