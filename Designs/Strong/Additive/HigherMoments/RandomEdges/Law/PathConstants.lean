import Designs.KCopies.Averages.RandomEdge
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion

/-!
# Random gates drawn from a weight `w`: sector bounds and relaxation

Notation of `Designs/KCopies/Averages/RandomEdge.lean`: `w : Edge n → ℝ` a probability vector (`hw0 : ∀ e, 0 ≤ w e`,
`hw1 : ∑ e, w e = 1`), `Φ = Σ_e w_e E_e` (`avgGateCEw`), `Φ^T = annChanW p p' α w T`, `E = haarCE`,
`x(ρ) = D(ρ‖Eρ)`, `g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`). This file holds the sector bounds and
the relaxation engine for these channels.

## Main definitions

* `SecLeW n q w p p' T t`: `x(Φ^T ρ) ≤ t` for every positive definite state of the sector `(p, p')`;

## Main results

* `SecLeW.mono`;
* `annEngineW` (the relaxation engine): a static bound `x ≤ c g_w + β` along the trajectory for `s < N`,
  `0 ≤ c ≤ A`, `N ≥ (1 + A) Λ` gives `x_N ≤ tmin/2 + β`.

`SecLeW` in every sector gives a forward error bound by `aFwdLe_iidLawW_of_secLeW`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/SmallSystems.lean`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {θ : ℝ}

/-! ## Sector bounds for gates drawn from `w` -/

/-- `SecLeI` for `T` i.i.d. gates on edges drawn from `w`. -/
def SecLeW (n q : ℕ) (w : Edge n → ℝ) (p p' T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
      Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t

theorem SecLeW.mono {w : Edge n → ℝ} {p p' T : ℕ} {t t' : ℝ} (h : SecLeW n q w p p' T t) (ht : t ≤ t') :
    SecLeW n q w p p' T t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

/-! ## The relaxation engine -/

/-- **Engine** (`w`-copy of `annEngine`): a static bound `x ≤ c g_w + β` along the trajectory `Φ^s ρ` for `s < N`
with `0 ≤ c ≤ A` and `N ≥ (1 + A) Λ` gives `x_N ≤ tmin/2 + β`. -/
theorem annEngineW (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {p p' : ℕ} (hpk : p + p' ≤ k)
    {c A β : ℝ} (hc : 0 ≤ c) (hcA : c ≤ A) (hβ : 0 ≤ β)
    {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) {N : ℕ} (hN : (1 + A) * arbLam n q k θ ≤ N)
    (hstat : ∀ s < N, Rqc.Drel (annChanW p p' α w s ρ) (haarCE p p' α (annChanW p p' α w s ρ)) ≤
      c * gAvgW p p' α w (annChanW p p' α w s ρ) + β) :
    Rqc.Drel (annChanW p p' α w N ρ) (haarCE p p' α (annChanW p p' α w N ρ)) ≤ midTmin k θ / 2 + β := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (annChanW p p' α w s ρ) (haarCE p p' α (annChanW p p' α w s ρ))
    with hxdef
  have hpd : ∀ s, (annChanW p p' α w s ρ).PosDef := fun s => posDef_annChanW p p' α w hw0 hw1 s hρ
  have htrs : ∀ s, (annChanW p p' α w s ρ).trace.re = 1 := fun s => by
    rw [trace_annChanW p p' α w hw1]; exact htr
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
    have hdrop : x (s + 1) ≤ x s - gAvgW p p' α w (annChanW p p' α w s ρ) := by
      show Rqc.Drel (annChanW p p' α w (s + 1) ρ) (haarCE p p' α (annChanW p p' α w (s + 1) ρ)) ≤ _
      rw [annChanW_succ]
      exact Drel_haarCE_avgGateCEw_le p p' α w hw0 hw1 (hpd s) (htrs s)
    have hst : x s ≤ c * gAvgW p p' α w (annChanW p p' α w s ρ) + β := hstat s hs
    have hg := gAvgW_nonneg p p' α w hw0 (hpd s) (htrs s)
    have hcm : c * gAvgW p p' α w (annChanW p p' α w s ρ) ≤ c * (x s - x (s + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    linarith
  exact midRec_le_half (L := n) (D := 1) hq hk hn2 le_rfl hθ hθ2 hc hcA hβ hx0 hxI hN' hstep

end StrongKDesign
