import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Middle
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.SeedMarginals

/-!
# The error of one sector from the decay of traceless states

A sector `(p, r)` is embedded into the direct sum of its traceless parts `(p − j, r − j)`. A seed of `T₁` random gates
with `(1,1)` error `z` gives the pair marginals of every part (`margH_annChanW`); a filter moves the state by
`√(4 p r z)` to one whose parts have Bell weights at most `max 4 z⁻¹ · α^|A|` (`exists_filtered`); `S` gates bring every
part within relative entropy `t` of Haar; `s₂` gates contract the rest. This is `sum_abs_le_of_filtered`
(`Sweeps/MiddleSeed.lean`) for averaged channels.

## Main results

* **`sum_abs_le_of_filtered_annChanW`**: the bound `4 √(4 p r z) + 2 √t + √(c min p r)` for one measurement;
* `parErrLe_iidLawW_of_filtered`: the parallel error is at most `β` if `k² z ≤ (β/8)²`, `t ≤ (β/4)²`, `c k ≤ β²`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q k : ℕ}

/-- **One sector**: seed, decay of the traceless parts, contraction. -/
theorem sum_abs_le_of_filtered_annChanW (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ S s₂ : ℕ} {z : ℝ} (hz : 0 < z)
    (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1) (hW : ParErrLe (iidLawW n q w T₁) 1 1 z) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β σ →
      Rqc.Drel (annChanW P R β w S σ) (haarCE P R β (annChanW P R β w S σ)) ≤ t)
    (hc : ∀ (β : Type) [Fintype β] [DecidableEq β] (X : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ),
      haarCE p r β X = 0 → hsN (annChanW p r β w s₂ X) ≤ c * hsN X)
    {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) (M : Ω → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)
    (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * annChanW p r α w s₂ (annChanW p r α w S (annChanW p r α w T₁ ρ))).trace.re -
        (M o * haarCE p r α ρ).trace.re| ≤
      4 * Real.sqrt (4 * ((p : ℝ) * r) * z) + 2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) := by
  sorry

/-- **The parallel error of one sector**, at accuracy `β`. -/
theorem parErrLe_iidLawW_of_filtered (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T₁ S s₂ : ℕ} {z β : ℝ} (hβ : 0 < β) (hz : 0 < z)
    (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1) (hW : ParErrLe (iidLawW n q w T₁) 1 1 z) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β' : Type) [Fintype β'] [DecidableEq β']
      (σ : Matrix (PReg n q P R × β') (PReg n q P R × β') ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β') →
      harmProj n q P R β' * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β' σ →
      Rqc.Drel (annChanW P R β' w S σ) (haarCE P R β' (annChanW P R β' w S σ)) ≤ t)
    (hc : ∀ (β' : Type) [Fintype β'] [DecidableEq β'] (X : Matrix (PReg n q p r × β') (PReg n q p r × β') ℂ),
      haarCE p r β' X = 0 → hsN (annChanW p r β' w s₂ X) ≤ c * hsN X)
    (hzβ : (k : ℝ) ^ 2 * z ≤ (β / 8) ^ 2) (htβ : t ≤ (β / 4) ^ 2) (hcβ : c * k ≤ β ^ 2) :
    ParErrLe (iidLawW n q w (T₁ + S + s₂)) p r β := by
  intro α Ω _ _ _ x
  have hρ : x.ρ ∈ Rqc.stateSet (PReg n q p r × α) := ⟨x.ρ_psd, by rw [x.ρ_trace, Complex.one_re]⟩
  show (1 / 2 : ℝ) * ∑ o, |iidLawW n q w (T₁ + S + s₂) (fun U => parProb x U o) -
    haarLaw (fun U => parProb x U o)| ≤ β
  simp only [iidLawW_parProb, haarLaw_parProb]
  have h := sum_abs_le_of_filtered_annChanW hq hk hn hpr hw0 hw1 hz hz1 hW ht hc0 hdecay hc hρ x.M x.M_psd x.M_sum
  have e : annChanW p r α w s₂ (annChanW p r α w S (annChanW p r α w T₁ x.ρ)) =
      annChanW p r α w (T₁ + S + s₂) x.ρ := by
    rw [annChanW_add p r α w (T₁ + S) s₂, annChanW_add p r α w T₁ S]
  rw [e] at h
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hprR : (p : ℝ) + r ≤ k := by exact_mod_cast hpr
  have hsq : 4 * ((p : ℝ) * r) ≤ (k : ℝ) ^ 2 := by
    have h1 : ((p : ℝ) + r) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hprR 2
    nlinarith only [h1, sq_nonneg ((p : ℝ) - r)]
  have h1 : Real.sqrt (4 * ((p : ℝ) * r) * z) ≤ β / 8 :=
    (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hsq hz.le).trans hzβ)).trans_eq (Real.sqrt_sq (by positivity))
  have h2 : Real.sqrt t ≤ β / 4 := (Real.sqrt_le_sqrt htβ).trans_eq (Real.sqrt_sq (by positivity))
  have h3 : Real.sqrt (c * (min p r : ℕ)) ≤ β := by
    have hm : c * (min p r : ℕ) ≤ c * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : min p r ≤ k)) hc0
    exact (Real.sqrt_le_sqrt (hm.trans hcβ)).trans_eq (Real.sqrt_sq hβ.le)
  linarith only [h, h1, h2, h3]

end StrongKDesign

end
