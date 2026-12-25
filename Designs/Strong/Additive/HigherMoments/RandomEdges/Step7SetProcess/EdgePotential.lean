import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Stages

/-!
# The potential for one edge

Lemma 7 of `Notes/13_12_single_log_middle_any_graph.tex`, Section 5.2. For an edge `f` (any element of `Sym2 V`),
the source function is `σ_f (A, Γ, m) = #{(x, y) ∈ ∂A : f ∈ Γ ∪ {xy}} / E`, and with `ω = 1 + μ/Es` (`Es > 0` a time scale; `Es = E` is the original case),
`α = ω/(ω(1 − λ) − μ)`, `γ = ω(αλ + 1)`,

  `Ψ_f = α 𝟙[f ∈ Γ] + γ ∑_{u ∈ f} V_u`

satisfies `Ψ_f ≥ ω σ_f + ω Q Ψ_f` at active states with `E ≤ Es |∂A|` (here `σ_f` and `Q` keep `E`;
`omC`, `alphaC`, `gammaC`, `Psi` take the time scale in their last real argument).

## Main results

* `omC`, `alphaC`, `gammaC`, `alphaC_facts`: the constants and their bounds `α ≤ 2/(1 − λ)`,
  `γ ≤ 2 (2/(1 − λ) + 1)`.
* `chi`, `sig`, `ends`, `Psi`.
* `Q_chi_le`, `sig_of_mem`, `sig_le_ends`: the one-step facts about `𝟙[f ∈ Γ]` and `σ_f`.
* `Psi_nonneg`, `Psi_step`: Lemma 7.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ω = 1 + μ/E`. -/
def omC (mu E : ℝ) : ℝ := 1 + mu / E

/-- `α = ω/(ω(1 − λ) − μ)`. -/
def alphaC (lam mu E : ℝ) : ℝ := omC mu E / (omC mu E * (1 - lam) - mu)

/-- `γ = ω(αλ + 1)`. -/
def gammaC (lam mu E : ℝ) : ℝ := omC mu E * (alphaC lam mu E * lam + 1)

/-- The constants for `0 < λ < 1`, `0 ≤ μ ≤ (1 − √λ)/2`, `E ≥ 1`. -/
theorem alphaC_facts {lam mu E : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - Real.sqrt lam) / 2) (hE : 1 ≤ E) :
    1 ≤ omC mu E ∧ omC mu E ≤ 2 ∧ 0 ≤ alphaC lam mu E ∧
      alphaC lam mu E * (omC mu E * (1 - lam) - mu) = omC mu E ∧
      alphaC lam mu E ≤ 2 / (1 - lam) ∧ 0 ≤ gammaC lam mu E ∧
      gammaC lam mu E ≤ 2 * (2 / (1 - lam) + 1) := by
  obtain ⟨hρ0, hρ1, -, -, -, hlρ⟩ := sqrt_facts hlam0 hlam1
  have hmu' : mu ≤ (1 - lam) / 2 := by linarith
  have hmuE : mu / E ≤ mu := div_le_self hmu0 hE
  have hom1 : 1 ≤ omC mu E := by unfold omC; have := div_nonneg hmu0 (by linarith : (0 : ℝ) ≤ E); linarith
  have hom2 : omC mu E ≤ 2 := by unfold omC; linarith
  have hden : omC mu E * (1 - lam) / 2 ≤ omC mu E * (1 - lam) - mu := by nlinarith
  have hden0 : 0 < omC mu E * (1 - lam) - mu := by nlinarith
  have hα0 : 0 ≤ alphaC lam mu E := div_nonneg (by linarith) hden0.le
  have hαid : alphaC lam mu E * (omC mu E * (1 - lam) - mu) = omC mu E := by
    unfold alphaC; field_simp
  have hα2 : alphaC lam mu E ≤ 2 / (1 - lam) := by
    unfold alphaC
    rw [div_le_div_iff₀ hden0 (by linarith)]
    nlinarith
  have hγ0 : 0 ≤ gammaC lam mu E := by
    unfold gammaC; exact mul_nonneg (by linarith) (by nlinarith)
  have hγ2 : gammaC lam mu E ≤ 2 * (2 / (1 - lam) + 1) := by
    unfold gammaC
    have h1 : alphaC lam mu E * lam + 1 ≤ 2 / (1 - lam) + 1 := by nlinarith
    have h2 : 0 ≤ alphaC lam mu E * lam + 1 := by nlinarith
    nlinarith
  exact ⟨hom1, hom2, hα0, hαid, hα2, hγ0, hγ2⟩

omit [Fintype V] in
/-- `𝟙[f ∈ Γ]`. -/
def chi (f : Sym2 V) (s : State V) : ℝ := if f ∈ s.2.1 then 1 else 0

/-- The source `σ_f (A, Γ, m) = #{(x, y) ∈ ∂A : f ∈ Γ ∪ {xy}} / E`. -/
def sig (E : ℝ) (f : Sym2 V) (s : State V) : ℝ :=
  ((bd G s.1).filter (fun p => f ∈ insert s(p.1, p.2) s.2.1)).card / E

/-- The endpoints of `f`. -/
def ends (f : Sym2 V) : Finset V := univ.filter (· ∈ f)

/-- The potential `Ψ_f = α 𝟙[f ∈ Γ] + γ ∑_{u ∈ f} V_u`. -/
def Psi (lam mu Es : ℝ) (L amax : ℕ) (f : Sym2 V) : State V → ℝ :=
  alphaC lam mu Es • chi f + gammaC lam mu Es • ∑ u ∈ ends f, Vu G lam L amax u

variable {G}

omit [Fintype V] in
theorem chi_nonneg (f : Sym2 V) (s : State V) : 0 ≤ chi f s := by
  unfold chi; split_ifs <;> norm_num

/-- `Q 𝟙[f ∈ Γ] ≤ (1 − |∂A|/E) 𝟙[f ∈ Γ] + λ σ_f`. -/
theorem Q_chi_le {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (f : Sym2 V) (s : State V) :
    Q G lam E L (chi f) s ≤ (1 - (bd G s.1).card / E) * chi f s + lam * sig G E f s := by
  rw [Q_apply]
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hterm : ∀ p ∈ bd G s.1, ind L (minus s p).1 * chi f (minus s p) + ind L (plus s p).1 * chi f (plus s p)
      ≤ 2 * (if f ∈ insert s(p.1, p.2) s.2.1 then 1 else 0) := by
    intro p _
    have e1 : chi f (minus s p) = if f ∈ insert s(p.1, p.2) s.2.1 then 1 else 0 := rfl
    have e2 : chi f (plus s p) = if f ∈ insert s(p.1, p.2) s.2.1 then 1 else 0 := rfl
    rw [e1, e2]
    have h0 : (0 : ℝ) ≤ if f ∈ insert s(p.1, p.2) s.2.1 then 1 else 0 := by split_ifs <;> norm_num
    have := ind_mul_le (L := L) (A := (minus s p).1) h0 (fun _ _ => le_refl _)
    have := ind_mul_le (L := L) (A := (plus s p).1) h0 (fun _ _ => le_refl _)
    linarith
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_boole] at hsum
  have := mul_le_mul_of_nonneg_left hsum hc
  have e : lam / (2 * E) * (2 * ((bd G s.1).filter (fun p => f ∈ insert s(p.1, p.2) s.2.1)).card)
      = lam * sig G E f s := by
    unfold sig; field_simp
  linarith

theorem sig_of_mem {E : ℝ} {f : Sym2 V} {s : State V} (hf : f ∈ s.2.1) :
    sig G E f s = (bd G s.1).card / E := by
  unfold sig
  rw [filter_true_of_mem fun p _ => mem_insert_of_mem hf]

/-- If `f ∉ Γ`, at most one crossing edge has underlying edge `f`, and its inside endpoint is in `f ∩ A`. -/
theorem sig_le_ends {E : ℝ} (hE : 0 < E) {f : Sym2 V} {s : State V} (hf : f ∉ s.2.1) :
    sig G E f s ≤ ∑ u ∈ ends f, (if u ∈ s.1 then 1 else 0) / E := by
  unfold sig
  rw [← sum_div, sum_boole]
  refine div_le_div_of_nonneg_right ?_ hE.le
  have hcard : ((bd G s.1).filter (fun p => f ∈ insert s(p.1, p.2) s.2.1)).card
      ≤ ((ends f).filter (· ∈ s.1)).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      have hp' := mem_filter.mp (mem_coe.mp hp)
      have hfp : f = s(p.1, p.2) := by
        rcases mem_insert.mp hp'.2 with h | h
        · exact h
        · exact absurd h hf
      simp only [coe_filter, ends, mem_filter, mem_univ, true_and]
      exact ⟨hfp ▸ Sym2.mem_mk_left _ _, (mem_bd.mp hp'.1).1⟩
    · intro p hp q hq hpq
      have hp' := mem_filter.mp (mem_coe.mp hp)
      have hq' := mem_filter.mp (mem_coe.mp hq)
      have hfp : f = s(p.1, p.2) := by
        rcases mem_insert.mp hp'.2 with h | h
        · exact h
        · exact absurd h hf
      have hfq : f = s(q.1, q.2) := by
        rcases mem_insert.mp hq'.2 with h | h
        · exact h
        · exact absurd h hf
      have hpq' : p.1 = q.1 := hpq
      have : s(p.1, p.2) = s(p.1, q.2) := by rw [← hfp, hfq, hpq']
      exact Prod.ext hpq' (Sym2.congr_right.mp this)
  exact_mod_cast hcard

theorem Psi_apply {lam mu Es : ℝ} {L amax : ℕ} (f : Sym2 V) (s : State V) :
    Psi G lam mu Es L amax f s =
      alphaC lam mu Es * chi f s + gammaC lam mu Es * ∑ u ∈ ends f, Vu G lam L amax u s := by
  simp only [Psi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

theorem Q_Psi {lam mu E Es : ℝ} {L amax : ℕ} (f : Sym2 V) (s : State V) :
    Q G lam E L (Psi G lam mu Es L amax f) s =
      alphaC lam mu Es * Q G lam E L (chi f) s
        + gammaC lam mu Es * ∑ u ∈ ends f, Q G lam E L (Vu G lam L amax u) s := by
  simp only [Psi, map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

theorem Psi_nonneg (hdeg : ∀ x, 1 ≤ deg G x) {lam mu Es : ℝ} {L amax : ℕ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2) (hEs : 1 ≤ Es) (ha : 1 ≤ amax)
    (f : Sym2 V) (s : State V) : 0 ≤ Psi G lam mu Es L amax f s := by
  obtain ⟨-, -, hα0, -, -, hγ0, -⟩ := alphaC_facts hlam0 hlam1 hmu0 hmu hEs
  rw [Psi_apply]
  exact add_nonneg (mul_nonneg hα0 (chi_nonneg f s))
    (mul_nonneg hγ0 (sum_nonneg fun u _ => Vu_nonneg hdeg hlam0 hlam1 ha u s))

/-- **Lemma 7 of the note**: `Ψ_f ≥ ω σ_f + ω Q Ψ_f` at active states, with `ω = 1 + μ/Es` and
`E ≤ Es |∂A|`. -/
theorem Psi_step (hdeg : ∀ x, 1 ≤ deg G x) {lam mu E Es : ℝ} {L amax : ℕ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2) (hE0 : 0 < E) (hEs : 1 ≤ Es)
    (ha : 1 ≤ amax)
    (f : Sym2 V) {s : State V} (hA1 : 1 ≤ s.1.card) (hAm : s.1.card ≤ s.2.2) (hmL : s.2.2 < L)
    (hB : 1 ≤ (bd G s.1).card) (hBs : E ≤ Es * (bd G s.1).card) :
    omC mu Es * sig G E f s + omC mu Es * Q G lam E L (Psi G lam mu Es L amax f) s
      ≤ Psi G lam mu Es L amax f s := by
  obtain ⟨hom1, -, hα0, hαid, -, hγ0, -⟩ := alphaC_facts hlam0 hlam1 hmu0 hmu hEs
  have hEs0 : 0 < Es := by linarith
  rw [Q_Psi, Psi_apply]
  set om := omC mu Es with hom
  set α := alphaC lam mu Es
  set γ := gammaC lam mu Es with hγ
  set SV := ∑ u ∈ ends f, Vu G lam L amax u s
  set SQ := ∑ u ∈ ends f, Q G lam E L (Vu G lam L amax u) s
  set SI := ∑ u ∈ ends f, (if u ∈ s.1 then (1 : ℝ) else 0) / E
  have hV : SI + om * SQ ≤ SV := by
    have := sum_le_sum fun u (_ : u ∈ ends f) =>
      Vu_step (G := G) (L := L) hdeg hlam0 hlam1 hE0 hEs0 hmu0 hmu ha (amax := amax) u hA1 hAm hmL hB hBs
    rw [sum_add_distrib, ← mul_sum] at this
    exact this
  have hSI : 0 ≤ SI := sum_nonneg fun u _ => div_nonneg (by split_ifs <;> norm_num) hE0.le
  have hQchi := Q_chi_le (G := G) (L := L) hlam0.le hE0 f s
  have hγV : om * (γ * SQ) ≤ γ * (SV - SI) := by
    have := mul_le_mul_of_nonneg_left (show om * SQ ≤ SV - SI by linarith) hγ0
    linarith
  have homα : 0 ≤ om * α := mul_nonneg (by linarith) hα0
  have hαQ := mul_le_mul_of_nonneg_left hQchi homα
  by_cases hf : f ∈ s.2.1
  · have hchi : chi f s = 1 := by unfold chi; rw [ite_eq_left hf]
    rw [sig_of_mem hf] at hQchi hαQ ⊢
    rw [hchi] at hQchi hαQ ⊢
    set x := ((bd G s.1).card : ℝ) / E with hx
    have hB' : (1 : ℝ) ≤ (bd G s.1).card := by exact_mod_cast hB
    have key : om * x + om * α * ((1 - x) * 1 + lam * x)
        = α - α * mu * (((bd G s.1).card : ℝ) / E - 1 / Es) := by
      rw [hx, hom, omC] at *
      linear_combination (-(((bd G s.1).card : ℝ) / E)) * hαid
    have hxs : 1 / Es ≤ ((bd G s.1).card : ℝ) / E := by
      rw [div_le_div_iff₀ hEs0 hE0]
      have : E ≤ Es * ((bd G s.1).card : ℝ) := hBs
      linarith
    have hpos : 0 ≤ α * mu * (((bd G s.1).card : ℝ) / E - 1 / Es) :=
      mul_nonneg (mul_nonneg hα0 hmu0) (by linarith)
    have hγSI := mul_nonneg hγ0 hSI
    linarith [hαQ, hγV, key, hγSI, hpos]
  · have hchi : chi f s = 0 := by unfold chi; rw [ite_eq_right hf]
    rw [hchi] at hQchi hαQ ⊢
    have hsig := sig_le_ends (G := G) hE0 hf
    have hsig0 : 0 ≤ sig G E f s := div_nonneg (Nat.cast_nonneg _) hE0.le
    have hγsig : om * sig G E f s + om * α * (lam * sig G E f s) = γ * sig G E f s := by
      rw [hγ, gammaC]; ring
    have := mul_le_mul_of_nonneg_left hsig hγ0
    nlinarith

end StrongKDesign.SetChain
