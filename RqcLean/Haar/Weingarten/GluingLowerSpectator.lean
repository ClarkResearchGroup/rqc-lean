import RqcLean.Haar.Weingarten.GluingLower

/-!
# The lower half of the gluing lemma in the presence of a spectator

Transfers `twBC_comp_twAB_cpLe_lower` and the two-sided sandwich of `RqcLean/Haar/Weingarten/GluingLower.lean` to
any index `I` with a decomposition `h : I ≃ S × Trip α β γ k`, as `RqcLean/Haar/Weingarten/GluingSpectator.lean` does
for the upper half.

## Main results

* `twBC_comp_twAB_cpLe_lower_spec`: `glueConstLow · E_{ABC} ≤_CP E_{BC} ∘ E_{AB}` for `k ≤ D_B`, `γ_B < 1`;
* `twBC_comp_twAB_cpLe_lower_exp_spec`: `exp (-3 k² / D_B) · E_{ABC} ≤_CP E_{BC} ∘ E_{AB}` for `2 k² ≤ D_B`;
* `twBC_comp_twAB_cpLe_two_sided_spec`: `(1 - δ) E_{ABC} ≤_CP E_{BC} ∘ E_{AB} ≤_CP (1 + δ) E_{ABC}` with
  `δ = exp (4 k² / D_B) - 1` (`glueDelta`).
-/

open scoped ComplexOrder

noncomputable section

namespace Rqc.Weingarten

section TripleSpectatorLower

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ} [Nonempty α] [Nonempty β] [Nonempty γ]
  {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- **Lower gluing with a spectator.** For `h : I ≃ S × Trip α β γ k`, `k ≤ D_B` and `γ(D_B, k) < 1`:
`glueConstLow · E_{ABC} ≤_CP E_{BC} ∘ E_{AB}`. -/
theorem twBC_comp_twAB_cpLe_lower_spec (h : I ≃ S × Trip α β γ k) (hk : k ≤ Fintype.card β)
    (hγ : glueGamma (Fintype.card β) k < 1) :
    CPLe (((glueConstLow α β γ k : ℝ) : ℂ) • regionTwirl (α × β × γ) k (specE h (eABC α β γ k)))
      (regionTwirl (β × γ) k (specE h (eBC α β γ k)) ∘ₗ regionTwirl (α × β) k (specE h (eAB α β γ k))) := by
  rw [regionTwirl_specE, regionTwirl_specE, regionTwirl_specE, ← ampConj_comp, ← ampConj_smul]
  exact CPLe.ampConj h (twBC_comp_twAB_cpLe_lower hk hγ)

/-- **Lower gluing with a spectator and a simple constant**: for `2 k² ≤ D_B`,
`exp (-3 k² / D_B) · E_{ABC} ≤_CP E_{BC} ∘ E_{AB}`. -/
theorem twBC_comp_twAB_cpLe_lower_exp_spec (h : I ≃ S × Trip α β γ k) (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (((Real.exp (-(3 * (k : ℝ) ^ 2 / Fintype.card β)) : ℝ) : ℂ) •
        regionTwirl (α × β × γ) k (specE h (eABC α β γ k)))
      (regionTwirl (β × γ) k (specE h (eBC α β γ k)) ∘ₗ regionTwirl (α × β) k (specE h (eAB α β γ k))) := by
  rw [regionTwirl_specE, regionTwirl_specE, regionTwirl_specE, ← ampConj_comp, ← ampConj_smul]
  exact CPLe.ampConj h (twBC_comp_twAB_cpLe_lower_exp h2k)

/-- **Two-sided gluing with a spectator**: for `2 k² ≤ D_B` and `δ = exp (4 k² / D_B) - 1`,
`(1 - δ) E_{ABC} ≤_CP E_{BC} ∘ E_{AB} ≤_CP (1 + δ) E_{ABC}`. -/
theorem twBC_comp_twAB_cpLe_two_sided_spec (h : I ≃ S × Trip α β γ k) (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (((1 - glueDelta k (Fintype.card β) : ℝ) : ℂ) • regionTwirl (α × β × γ) k (specE h (eABC α β γ k)))
        (regionTwirl (β × γ) k (specE h (eBC α β γ k)) ∘ₗ regionTwirl (α × β) k (specE h (eAB α β γ k))) ∧
      CPLe (regionTwirl (β × γ) k (specE h (eBC α β γ k)) ∘ₗ regionTwirl (α × β) k (specE h (eAB α β γ k)))
        (((1 + glueDelta k (Fintype.card β) : ℝ) : ℂ) • regionTwirl (α × β × γ) k (specE h (eABC α β γ k))) := by
  rw [regionTwirl_specE, regionTwirl_specE, regionTwirl_specE, ← ampConj_comp, ← ampConj_smul]
  exact ⟨CPLe.ampConj h (twBC_comp_twAB_cpLe_two_sided h2k).1, by
    rw [← ampConj_smul]; exact CPLe.ampConj h (twBC_comp_twAB_cpLe_two_sided h2k).2⟩

end TripleSpectatorLower

end Rqc.Weingarten
