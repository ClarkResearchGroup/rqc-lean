import RqcLean.Entropy.DPI
import RqcLean.Channel.Choi

/-!
# Additive gluing: relative entropy under a CP upper bound

The entropy step of the additive form of Eisert's Lemma 4.4 (roadmap §1(b)). If a product `P` of conditional
expectations is dominated in the completely positive order by a multiple of a map `F`, `P ≤_CP c F`, then for
every state `ρ`

  `D(ρ‖Fρ) ≤ D(ρ‖Pρ) + log c`,

by operator monotonicity of the logarithm (`Pρ ≤ c Fρ`, so `log Fρ ≥ log Pρ − log c`). Combined with the chain
rule `D(ρ‖E₀ ⋯ E_{m−1} ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ)` (`Drel_ofFn_prod_le`) this gives the additive gluing bound

  `D(ρ‖Fρ) ≤ Σᵢ D(ρ‖Eᵢ ρ) + log c`.

The multiplicative gluing factor of the notes (8) becomes 1, at the cost of the additive `log c`; only the upper
half of the CP sandwich is used. With the Schuster–Haferkamp–Huang bound of `RqcLean/Haar/Weingarten/Gluing`,
`c = exp(4k²/D_B)` and `log c = 4k²/D_B`.

## Main results

* `Drel_le_Drel_add_log_of_le`: `σ ≤ c τ` (`σ ≻ 0`, `c > 0`) gives `D(ρ‖τ) ≤ D(ρ‖σ) + log c` for every state `ρ`;
* `Drel_le_Drel_add_log_of_cpLe`: the same for `σ = Pρ`, `τ = Fρ` with `P ≤_CP c F`;
* `Drel_le_sum_add_log_of_cpLe`: additive gluing, `D(ρ‖Fρ) ≤ Σᵢ D(ρ‖Eᵢ ρ) + log c` for conditional
  expectations `Eᵢ` with `E₀ ⋯ E_{m−1} ≤_CP c F` and `ρ ≻ 0` of trace one;
* `cpLe_ofFn_prod_of_chain`: CP domination along a chain of gluings. If `G_m = id` and
  `Eᵢ ∘ G_{i+1} ≤_CP cᵢ Gᵢ` for CP maps `Eᵢ`, then `E₀ ⋯ E_{m−1} ≤_CP (∏ᵢ cᵢ) G₀` (Eisert's (4.25), upper half:
  `G_i` is the twirl of the union of the tiles merged so far, `E_i` the block twirl that merges the next tile);
* `Drel_le_sum_add_sum_log_of_chain`: the resulting additive gluing bound
  `D(ρ‖G₀ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ) + Σᵢ log cᵢ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **Relative entropy under a Loewner upper bound.** If `σ ≤ c τ` with `σ ≻ 0` and `c > 0`, then
`D(ρ‖τ) ≤ D(ρ‖σ) + log c` for every `ρ ⪰ 0` of trace one. -/
theorem Drel_le_Drel_add_log_of_le {ρ σ τ : Mat} (hρ : ρ.PosSemidef) (hρtr : ρ.trace.re = 1) (hσ : σ.PosDef)
    {c : ℝ} (hc : 0 < c) (hle : (c • τ - σ).PosSemidef) : Drel ρ τ ≤ Drel ρ σ + Real.log c := by
  have hle' : (τ - c⁻¹ • σ).PosSemidef := by
    have h := hle.smul (inv_pos.2 hc).le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have h := re_trace_mul_mlog_ge_of_le hρ hσ (inv_pos.2 hc) hle'
  rw [Real.log_inv, hρtr, mul_one] at h
  unfold Drel
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- **Relative entropy under a CP upper bound.** If `P ≤_CP c F` (`c > 0`) and `Pρ ≻ 0`, then
`D(ρ‖Fρ) ≤ D(ρ‖Pρ) + log c` for every `ρ ⪰ 0` of trace one. -/
theorem Drel_le_Drel_add_log_of_cpLe {P F : Mat →ₗ[ℂ] Mat} {c : ℝ} (hc : 0 < c) (h : CPLe P ((c : ℂ) • F))
    {ρ : Mat} (hρ : ρ.PosSemidef) (hρtr : ρ.trace.re = 1) (hPρ : (P ρ).PosDef) :
    Drel ρ (F ρ) ≤ Drel ρ (P ρ) + Real.log c := by
  have hle := h.posSemidef_sub_apply hρ
  rw [LinearMap.smul_apply, Complex.coe_smul] at hle
  exact Drel_le_Drel_add_log_of_le hρ hρtr hPρ hc hle

/-- **Additive gluing** (Eisert's Lemma 4.4 in additive form). For conditional expectations `E₀, …, E_{m−1}` whose
ordered product is dominated by `c F` in the CP order (`E₀ ⋯ E_{m−1} ≤_CP c F`, `E₀` applied last),
`D(ρ‖Fρ) ≤ Σᵢ D(ρ‖Eᵢ ρ) + log c` for every `ρ ≻ 0` of trace one. -/
theorem Drel_le_sum_add_log_of_cpLe {m : ℕ} (E : Fin m → Mat →ₗ[ℂ] Mat) (hE : ∀ i, IsCondExp (E i))
    {F : Mat →ₗ[ℂ] Mat} {c : ℝ} (hc : 0 < c) (h : CPLe (List.ofFn E).prod ((c : ℂ) • F)) {ρ : Mat}
    (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Drel ρ (F ρ) ≤ ∑ i, Drel ρ (E i ρ) + Real.log c := by
  have hP : ((List.ofFn E).prod ρ).PosDef := posDef_listProd_apply (List.ofFn E) (fun F hF => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact hE i) hρ
  exact (Drel_le_Drel_add_log_of_cpLe hc h hρ.posSemidef hρtr hP).trans
    (add_le_add (Drel_ofFn_prod_le E hE hρ) le_rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- **CP domination along a chain of gluings.** Let `E₀, …, E_{m−1}` be CP maps and `G₀, …, G_m` maps with
`G_m = id` and `Eᵢ ∘ G_{i+1} ≤_CP cᵢ Gᵢ` (`cᵢ ≥ 0`). Then `E₀ ⋯ E_{m−1} ≤_CP (∏ᵢ cᵢ) G₀`. In the tile chain of
Eisert's Lemma 4.4, `E_{m−1}` is the first block twirl applied and `Gᵢ` the twirl over the union of the tiles that
`Eᵢ ⋯ E_{m−1}` has merged. -/
theorem cpLe_ofFn_prod_of_chain : ∀ {m : ℕ} (E : Fin m → Mat →ₗ[ℂ] Mat) (G : Fin (m + 1) → Mat →ₗ[ℂ] Mat)
    (c : Fin m → ℝ), (∀ i, 0 ≤ c i) → (∀ i, IsCP (E i)) → G (Fin.last m) = LinearMap.id →
    (∀ i, CPLe (E i ∘ₗ G i.succ) (((c i : ℝ) : ℂ) • G i.castSucc)) →
    CPLe (List.ofFn E).prod (((∏ i, c i : ℝ) : ℂ) • G 0)
  | 0, E, G, c, _, _, hlast, _ => by
    have hG : G 0 = LinearMap.id := hlast
    rw [hG, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul]
    exact CPLe.refl _
  | m + 1, E, G, c, hc, hE, hlast, h => by
    have ih := cpLe_ofFn_prod_of_chain (fun i : Fin m => E i.succ) (fun i : Fin (m + 1) => G i.succ)
      (fun i : Fin m => c i.succ) (fun i => hc _) (fun i => hE _) (by simpa only [Fin.succ_last] using hlast)
      (fun i : Fin m => by
        have h' := h i.succ
        rw [← Fin.succ_castSucc] at h'
        exact h')
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    set C : ℝ := ∏ i : Fin m, c i.succ with hCdef
    have hC0 : 0 ≤ C := Finset.prod_nonneg fun (i : Fin m) _ => hc i.succ
    have hC : (0 : ℂ) ≤ (C : ℂ) := by exact_mod_cast hC0
    have h1 : CPLe (E 0 ∘ₗ (List.ofFn fun i : Fin m => E i.succ).prod) (E 0 ∘ₗ ((C : ℂ) • G (Fin.succ 0))) :=
      CPLe.comp_left (hE 0) ih
    have h2 := (h 0).smul hC
    rw [Fin.castSucc_zero] at h2
    rw [LinearMap.comp_smul] at h1
    have h3 := h1.trans h2
    rw [smul_smul, mul_comm, ← Complex.ofReal_mul] at h3
    exact h3

/-- **Additive gluing along a chain.** Under the hypotheses of `cpLe_ofFn_prod_of_chain` with `cᵢ > 0` and
conditional expectations `Eᵢ`, `D(ρ‖G₀ρ) ≤ Σᵢ D(ρ‖Eᵢ ρ) + Σᵢ log cᵢ` for every `ρ ≻ 0` of trace one. -/
theorem Drel_le_sum_add_sum_log_of_chain {m : ℕ} (E : Fin m → Mat →ₗ[ℂ] Mat) (hE : ∀ i, IsCondExp (E i))
    (hEcp : ∀ i, IsCP (E i)) (G : Fin (m + 1) → Mat →ₗ[ℂ] Mat) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hlast : G (Fin.last m) = LinearMap.id)
    (h : ∀ i, CPLe (E i ∘ₗ G i.succ) (((c i : ℝ) : ℂ) • G i.castSucc)) {ρ : Mat} (hρ : ρ.PosDef)
    (hρtr : ρ.trace.re = 1) :
    Drel ρ (G 0 ρ) ≤ ∑ i, Drel ρ (E i ρ) + ∑ i, Real.log (c i) := by
  have hP := cpLe_ofFn_prod_of_chain E G c (fun i => (hc i).le) hEcp hlast h
  have key := Drel_le_sum_add_log_of_cpLe E hE (Finset.prod_pos fun i _ => hc i) hP hρ hρtr
  rwa [Real.log_prod (fun i _ => (hc i).ne')] at key

end Rqc
