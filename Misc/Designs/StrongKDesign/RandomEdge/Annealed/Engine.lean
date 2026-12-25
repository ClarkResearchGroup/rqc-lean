import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Base

/-!
# The annealed middle theorem: per-gate entropy production, the relaxation engine, averaging over orders

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Annealed/Chan.lean` and `Base.lean`: `Φ = Σ_e w_e E_e`
(`avgGateCE`), `E = haarCE`,
`x(ρ) = D(ρ‖Eρ)`, `g(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvg`).

* Per gate (`Drel_haarCE_avgGateCE_le`): `x(Φρ) ≤ x(ρ) − g(ρ)`. Since `E Φ = E`, `Eρ = Σ_e w_e Eρ`, and joint
  convexity gives `D(Φρ‖Eρ) ≤ Σ_e w_e D(E_e ρ‖Eρ)`; the chain rule for `E_e` with `E_e E = E` gives
  `D(ρ‖Eρ) = D(ρ‖E_e ρ) + D(E_e ρ‖Eρ)`.
* Engine (`annEngine`): a static bound `x ≤ c g + β` along the trajectory turns the per-gate drop into the
  relaxation form `x_{s+1} ≤ c (x_s − x_{s+1}) + β`, and `midRec_le_half` at `L = n`, `D = 1` applies.
* Averaging over orders (`vAvg`): for each position `j` with `j + 1 < n`, the map `v ↦ (v j, v (j + 1))` from
  orders onto ordered pairs of distinct sites has fibres of equal size, so the average over `v` of
  `D(ρ‖E_{(v j, v (j+1))} ρ)` is `g(ρ)`; some `v` is at most the average.

## Main results

* `Drel_haarCE_avgGateCE_le`, `annEngine : AnnEngine n q k θ`, `vAvg : VAvg n q`;
* `eng_sum_equiv`: `Σ_v f(v i0, v i1) = |Sym(n)| Σ_e w_e f(e)` for two positions `i0 ≠ i1` (`eng_posEdge`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-! ## Per-gate entropy production -/

private theorem eng_gAvg_nonneg {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    0 ≤ gAvg p p' α ρ := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg (unifW_nonneg e) ?_
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- **Entropy production of one random gate**: `D(Φρ‖E Φρ) ≤ D(ρ‖Eρ) − g(ρ)`. -/
theorem Drel_haarCE_avgGateCE_le (hn : 2 ≤ n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (avgGateCE p p' α ρ) (haarCE p p' α (avgGateCE p p' α ρ)) ≤
      Rqc.Drel ρ (haarCE p p' α ρ) - gAvg p p' α ρ := by
  have _ := htr
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  rw [haarCE_avgGateCE p p' α hn]
  set σ := haarCE p p' α ρ with hσ
  have hΦ : avgGateCE p p' α ρ = ∑ e : Edge n, unifW n e • gateCE p p' α e ρ := by
    simp only [avgGateCE, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (unifW n e) _).symm
  have hσsum : σ = ∑ e : Edge n, unifW n e • σ := by
    rw [← Finset.sum_smul, sum_unifW hn, one_smul]
  have hconv := Rqc.Drel_sum_smul_le Finset.univ (unifW n) (fun e => gateCE p p' α e ρ) (fun _ => σ)
    (fun e _ => unifW_nonneg e) (sum_unifW hn) (fun e _ => (isCondExp_gateCE p p' α e).posDef hρ)
    (fun _ _ => hE.posDef hρ)
  have hchain : ∀ e : Edge n,
      Rqc.Drel (gateCE p p' α e ρ) σ = Rqc.Drel ρ σ - Rqc.Drel ρ (gateCE p p' α e ρ) := by
    intro e
    have h := (isCondExp_gateCE p p' α e).Drel_chain' ρ σ
    rw [hσ, gateCE_haarCE] at h
    rw [hσ]
    linarith
  have hlhs : Rqc.Drel (avgGateCE p p' α ρ) σ =
      Rqc.Drel (∑ e : Edge n, unifW n e • gateCE p p' α e ρ) (∑ e : Edge n, unifW n e • σ) := by
    rw [← hσsum, hΦ]
  rw [hlhs]
  refine hconv.trans (le_of_eq ?_)
  simp only [hchain, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_unifW hn, one_mul, gAvg]

/-! ## The relaxation engine -/

/-- **The per-gate relaxation engine** (`AnnEngine`): a static bound `x ≤ c g + β` along the trajectory `Φ^s ρ`
for `s < N` with `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` gives `x_N ≤ tmin/2 + β`. -/
theorem annEngine (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    AnnEngine n q k θ := by
  intro p p' hpk c A β hc hcA hβ α _ _ ρ hρ htr N hN hstat
  set x : ℕ → ℝ := fun s => Rqc.Drel (annChan p p' α s ρ) (haarCE p p' α (annChan p p' α s ρ)) with hxdef
  have hpd : ∀ s, (annChan p p' α s ρ).PosDef := fun s => posDef_annChan p p' α hn2 s hρ
  have htrs : ∀ s, (annChan p p' α s ρ).trace.re = 1 := fun s => by
    rw [trace_annChan p p' α hn2]; exact htr
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hx0 : 0 ≤ x 0 :=
    Rqc.Drel_nonneg (hpd 0).posSemidef (hE.posDef (hpd 0)) (htrs 0) (by rw [hE.trace]; exact htrs 0)
  have hlog := log_q_pos hq
  have hxI : x 0 ≤ 2 * (k : ℝ) * (n : ℝ) ^ 1 * Real.log q := by
    refine (Drel_haarCE_le_index_n p p' α (by omega) (hpd 0) (htrs 0)).trans ?_
    have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      rw [mul_comm (k : ℝ)]
      exact_mod_cast Nat.mul_le_mul_left n hpk
    rw [pow_one]
    nlinarith
  have hN' : (1 + A) * midLam n 1 q k θ ≤ N := by rw [← arbLam_eq]; exact hN
  have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β := by
    intro s hs
    have hdrop : x (s + 1) ≤ x s - gAvg p p' α (annChan p p' α s ρ) := by
      show Rqc.Drel (annChan p p' α (s + 1) ρ) (haarCE p p' α (annChan p p' α (s + 1) ρ)) ≤ _
      rw [annChan_succ]
      exact Drel_haarCE_avgGateCE_le hn2 p p' α (hpd s) (htrs s)
    have hst : x s ≤ c * gAvg p p' α (annChan p p' α s ρ) + β := hstat s hs
    have hg := eng_gAvg_nonneg (hpd s) (htrs s)
    have hcm : c * gAvg p p' α (annChan p p' α s ρ) ≤ c * (x s - x (s + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  exact midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hc hcA hβ hx0 hxI hN' hstep

/-! ## Averaging over orders -/

/-- The ordered pair of sites at the positions `i0 ≠ i1` of the order `v`. -/
def eng_posEdge (v : Fin n ≃ Fin n) {i0 i1 : Fin n} (h : i0 ≠ i1) : Edge n :=
  ⟨(v i0, v i1), fun e => h (v.injective e)⟩

/-- The order `v` has the pair `e` at the positions `i0, i1` iff `v i0`, `v i1` are the two sites of `e`. -/
theorem eng_posEdge_eq_iff (v : Fin n ≃ Fin n) {i0 i1 : Fin n} (h : i0 ≠ i1) (e : Edge n) :
    eng_posEdge v h = e ↔ v i0 = e.1.1 ∧ v i1 = e.1.2 := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  rfl

/-- Some order puts the pair `e` at the positions `i0, i1`. -/
theorem eng_exists_equiv {i0 i1 : Fin n} (h : i0 ≠ i1) (e : Edge n) :
    ∃ w : Fin n ≃ Fin n, w i0 = e.1.1 ∧ w i1 = e.1.2 := by
  set u := Equiv.swap i0 e.1.1 with hu
  have hu0 : u i0 = e.1.1 := Equiv.swap_apply_left _ _
  refine ⟨u.trans (Equiv.swap (u i1) e.1.2), ?_, ?_⟩
  · rw [Equiv.trans_apply, hu0]
    refine Equiv.swap_apply_of_ne_of_ne (fun hc => h (u.injective (hu0.trans hc))) e.2
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- All fibres of `v ↦ (v i0, v i1)` have the size of the fibre of `(i0, i1)`. -/
theorem eng_card_fibre {i0 i1 : Fin n} (h : i0 ≠ i1) (e : Edge n) :
    (Finset.univ.filter fun v : Fin n ≃ Fin n => eng_posEdge v h = e).card =
      (Finset.univ.filter fun v : Fin n ≃ Fin n => eng_posEdge v h = eng_posEdge (Equiv.refl _) h).card := by
  obtain ⟨w, hw0, hw1⟩ := eng_exists_equiv h e
  refine Finset.card_bij' (fun v _ => v.trans w.symm) (fun v _ => v.trans w) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eng_posEdge_eq_iff] at hv ⊢
    refine ⟨?_, ?_⟩
    · rw [Equiv.trans_apply, hv.1, ← hw0, Equiv.symm_apply_apply]; rfl
    · rw [Equiv.trans_apply, hv.2, ← hw1, Equiv.symm_apply_apply]; rfl
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eng_posEdge_eq_iff] at hv ⊢
    refine ⟨?_, ?_⟩
    · rw [Equiv.trans_apply, hv.1, ← hw0]; rfl
    · rw [Equiv.trans_apply, hv.2, ← hw1]; rfl
  · intro v _
    ext x
    simp
  · intro v _
    ext x
    simp

/-- **Averaging a function of the pair at two positions over all orders**:
`Σ_v f(v i0, v i1) = |Sym(n)| Σ_e w_e f(e)`. -/
theorem eng_sum_equiv (hn : 2 ≤ n) {i0 i1 : Fin n} (h : i0 ≠ i1) (f : Edge n → ℝ) :
    ∑ v : Fin n ≃ Fin n, f (eng_posEdge v h) =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * ∑ e : Edge n, unifW n e * f e := by
  set c := (Finset.univ.filter fun v : Fin n ≃ Fin n => eng_posEdge v h = eng_posEdge (Equiv.refl _) h).card
  have hfib : ∀ g : Edge n → ℝ, ∑ v : Fin n ≃ Fin n, g (eng_posEdge v h) = (c : ℝ) * ∑ e : Edge n, g e := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ (fun v => eng_posEdge v h) (fun v => g (eng_posEdge v h)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : ∑ v ∈ Finset.univ.filter (fun v : Fin n ≃ Fin n => eng_posEdge v h = e), g (eng_posEdge v h) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n ≃ Fin n => eng_posEdge v h = e), g e :=
      Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    rw [hc, Finset.sum_const, eng_card_fibre h e, nsmul_eq_mul]
  have hsw := sum_unifW (n := n) hn
  simp only [unifW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsw
  have hcard := hfib (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcard
  rw [hfib f, hcard]
  simp only [unifW]
  rw [← Finset.mul_sum]
  calc (c : ℝ) * ∑ e : Edge n, f e
      = (c : ℝ) * ((Fintype.card (Edge n) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) - 1)))) * ∑ e : Edge n, f e := by
        rw [hsw, mul_one]
    _ = _ := by ring

/-- **Averaging over orders** (`VAvg`): for every state and every `1 ≤ b ≤ n`, some order `v` has
`Σ_{j < b − 1} D(ρ‖E_{(v j, v (j+1))} ρ) ≤ (b − 1) g(ρ)`. -/
theorem vAvg (hn : 2 ≤ n) : VAvg n q := by
  intro p p' α _ _ ρ b hb1 hbn
  set M : ℝ := (Fintype.card (Fin n ≃ Fin n) : ℝ) with hM
  have hkey : ∀ j ∈ Finset.range (b - 1),
      ∑ v : Fin n ≃ Fin n, vEdgeDrel p p' α v ρ j = M * gAvg p p' α ρ := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : j + 1 < n := by omega
    have hne : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hj'⟩ := by
      intro hc
      have := congrArg Fin.val hc
      simp at this
    rw [gAvg, ← eng_sum_equiv hn hne (fun e => Rqc.Drel ρ (gateCE p p' α e ρ))]
    refine Fintype.sum_congr _ _ fun v => ?_
    rw [vEdgeDrel, dite_eq_left hj']
    rfl
  have hsum : ∑ v : Fin n ≃ Fin n, ∑ j ∈ Finset.range (b - 1), vEdgeDrel p p' α v ρ j =
      ∑ v : Fin n ≃ Fin n, ((b : ℝ) - 1) * gAvg p p' α ρ := by
    rw [Finset.sum_comm, Finset.sum_congr rfl hkey, Finset.sum_const, Finset.card_range, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hb1, Nat.cast_one, hM]
    ring
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le ⟨Equiv.refl _, Finset.mem_univ _⟩ hsum.le
  exact ⟨v, hv⟩

end StrongKDesign
