import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Unroll

/-!
# The weighted count

Theorem 3 of `Notes/13_12_single_log_middle_any_graph.tex` (Section 5). Let `G` be a connected graph with `E` edges,
`0 < λ < 1`, `0 ≤ μ ≤ (1 − √λ)/2`, `ω = 1 + μ/Es` for a time scale `Es ≥ 1` with `E ≤ Es |∂A|` at active sets
(`Es = E` always works; `Es = E/c` if every active set has `|∂A| ≥ c`), `1 ≤ a_max < L ≤ n`. Let `H(t, A)`, `D(t, S)`, `j(t, f)` satisfy
(a) `H(t, ∅) = 0`, `H(0, A) ≤ b₀` for `|A| < L`, `H(t, A) ≤ b_L` for `|A| = L`; (b) the one-step inequality for
`1 ≤ |A| < L`; (c) `D(t, S) ≤ c_D ∑_{f ∈ Γ} j(t, f)` whenever `Good Γ S`, where `Good` is any predicate closed under
the steps of the process. For weighted starts `(Aᵢ, Γᵢ, wᵢ)` with `1 ≤ |Aᵢ| ≤ a_max`, `Good Γᵢ Aᵢ`, every site of
`Aᵢ` on an edge of `Γᵢ`, and edge multiplicity at most `ℓ₀`,

  `∑_{t ≤ T} ω^t ∑ᵢ wᵢ H(t, Aᵢ) ≤ W (b₀ Es/(1 − λ − μ) + λ b_L/(2(1 − λ)) ∑_{t ≤ T} ω^t)
      + c_S c_D (countConst λ · ℓ₀ a_max) ∑_{t < T} ω^t ∑_f j(t, f)`.

## Main results

* `count_claim`: the bound at every state of the invariant set, by induction on `T`, with the potentials
  `Es/(1 − λ − μ)` (for `b₀`), `λ/(2(1 − λ))` (for `b_L`) and `Ψ_f` (for the sources).
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

/-- Regrouping a shifted geometric sum. -/
theorem sum_shift (om β c : ℝ) (X Y : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), om ^ (t + 1) * (X t + β + c * Y t)
      = om * ∑ t ∈ range (T + 1), om ^ t * X t + β * (om * ∑ t ∈ range (T + 1), om ^ t)
        + c * ∑ t ∈ range (T + 1), om ^ (t + 1) * Y t := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- The constant part of the induction step. -/
theorem const_step {lam mu E Es b0 bL B K : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu)
    (hmu : mu < 1 - lam) (hE0 : 0 < E) (hEs : 1 ≤ Es) (hb0 : 0 ≤ b0) (hbL : 0 ≤ bL)
    (hBs : E ≤ Es * B) :
    b0 + (1 + mu / Es) * (b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * K)
        * (1 - (1 - lam) * B / E) + lam * bL * B / (2 * E) * ((1 + mu / Es) * K)
      ≤ b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * (1 + (1 + mu / Es) * K) := by
  have hEs0 : 0 < Es := by linarith
  have hd : 0 < 1 - lam - mu := by linarith
  have hl : 0 < 1 - lam := by linarith
  set om := 1 + mu / Es with hom
  set c0 := Es / (1 - lam - mu) with hc0
  set c1 := lam / (2 * (1 - lam)) with hc1
  have hom1 : 1 ≤ om := by have := div_nonneg hmu0 hEs0.le; linarith
  have hc00 : 0 ≤ c0 := div_nonneg hEs0.le hd.le
  have hc10 : 0 ≤ c1 := div_nonneg hlam0.le (by linarith)
  -- `b₀` part
  have hfac : om * c0 * (1 - (1 - lam) * B / E) ≤ c0 - 1 := by
    have h1 : 1 - (1 - lam) * B / E ≤ 1 - (1 - lam) / Es := by
      have : (1 - lam) / Es ≤ (1 - lam) * B / E := by
        rw [div_le_div_iff₀ hEs0 hE0]
        have := mul_le_mul_of_nonneg_left hBs hl.le
        linarith
      linarith
    have h2 : om * (1 - (1 - lam) / Es) ≤ 1 - (1 - lam - mu) / Es := by
      rw [hom]
      have : 0 ≤ mu / Es * ((1 - lam) / Es) := mul_nonneg (div_nonneg hmu0 hEs0.le) (div_nonneg hl.le hEs0.le)
      have e : (1 + mu / Es) * (1 - (1 - lam) / Es) = 1 - (1 - lam - mu) / Es - mu / Es * ((1 - lam) / Es) := by
        ring
      linarith
    have h3 : c0 * (1 - (1 - lam - mu) / Es) = c0 - 1 := by
      rw [hc0]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : (0 : ℝ) ≤ om) hc00)
    have h5 := mul_le_mul_of_nonneg_left h2 hc00
    nlinarith
  have hpart0 : b0 + om * (b0 * c0) * (1 - (1 - lam) * B / E) ≤ b0 * c0 := by
    have := mul_le_mul_of_nonneg_left hfac hb0
    nlinarith
  -- `b_L` part
  have hpartL : om * (bL * c1 * K) * (1 - (1 - lam) * B / E) + lam * bL * B / (2 * E) * (om * K)
      = bL * c1 * (om * K) := by
    rw [hc1]; field_simp; ring
  have hpartL' : bL * c1 * (om * K) ≤ bL * c1 * (1 + om * K) := by
    have : 0 ≤ bL * c1 := mul_nonneg hbL hc10
    nlinarith
  have e : om * (b0 * c0 + bL * c1 * K) * (1 - (1 - lam) * B / E)
      = om * (b0 * c0) * (1 - (1 - lam) * B / E) + om * (bL * c1 * K) * (1 - (1 - lam) * B / E) := by
    ring
  rw [e]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The bound along the process**, by induction on `T`. -/
theorem count_claim (hdeg : ∀ x, 1 ≤ deg G x) {lam mu E Es b0 bL cS cD : ℝ} {L amax : ℕ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2)
    (hE : 1 ≤ E) (hEs : 1 ≤ Es) (ha : 1 ≤ amax)
    (hBpos : ∀ A : Finset V, 1 ≤ A.card → A.card < L → 1 ≤ (bd G A).card)
    (hcut : ∀ A : Finset V, 1 ≤ A.card → A.card < L → E ≤ Es * (bd G A).card)
    (hBE : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E)
    (hb0 : 0 ≤ b0) (hbL : 0 ≤ bL) (hcS : 0 ≤ cS) (hcD : 0 ≤ cD)
    {H D : ℕ → Finset V → ℝ} {j : ℕ → Sym2 V → ℝ} {Good : Finset (Sym2 V) → Finset V → Prop}
    (hHempty : ∀ t, H t ∅ = 0) (hHinit : ∀ A, A.card < L → H 0 A ≤ b0)
    (hHL : ∀ t A, A.card = L → H t A ≤ bL)
    (hstep : ∀ t A, 1 ≤ A.card → A.card < L →
      H (t + 1) A ≤ (1 - (bd G A).card / E) * H t A
        + lam / (2 * E) * ∑ p ∈ bd G A, (H t (A.erase p.1) + H t (insert p.2 A))
        + cS / E * ∑ p ∈ bd G A, D t (insert p.2 A))
    (hGoodD : ∀ t Γ S, Good Γ S → D t S ≤ cD * ∑ f ∈ Γ, j t f)
    (hGoodStep : ∀ Γ A p, Good Γ A → p ∈ bd G A →
      Good (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ Good (insert s(p.1, p.2) Γ) (A.erase p.1))
    (hj : ∀ t f, 0 ≤ j t f) (T : ℕ) :
    ∀ s : State V, Inv Good L s → 1 ≤ s.1.card → s.1.card < L →
      ∑ t ∈ range (T + 1), omC mu Es ^ t * H t s.1
        ≤ (b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * ∑ t ∈ range (T + 1), omC mu Es ^ t)
          + cS * cD * ∑ t ∈ range T, omC mu Es ^ t * ∑ f, j t f * Psi G lam mu Es L amax f s := by
  obtain ⟨hρ0, hρ1, -, -, -, hlρ⟩ := sqrt_facts hlam0 hlam1
  obtain ⟨hom1, -, -, -, -, -, -⟩ := alphaC_facts hlam0 hlam1 hmu0 hmu hEs
  have hE0 : 0 < E := by linarith
  have hEs0 : 0 < Es := by linarith
  have hmu' : mu < 1 - lam := by linarith
  set om := omC mu Es with hom
  have hom0 : 0 ≤ om := by linarith
  have hc1 : 0 ≤ lam / (2 * (1 - lam)) := div_nonneg hlam0.le (by linarith)
  have hc0 : 1 ≤ Es / (1 - lam - mu) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  induction T with
  | zero =>
    intro s hs hA1 hAL
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, range_zero, sum_empty, mul_zero,
      add_zero]
    have := hHinit s.1 hAL
    have : b0 ≤ b0 * (Es / (1 - lam - mu)) := by nlinarith
    nlinarith [mul_nonneg hbL hc1]
  | succ T ih =>
    intro s hs hA1 hAL
    set K := ∑ t ∈ range (T + 1), om ^ t with hK
    have hK0 : 0 ≤ K := sum_nonneg fun t _ => pow_nonneg hom0 t
    set CT := b0 * (Es / (1 - lam - mu)) + bL * (lam / (2 * (1 - lam))) * K with hCT
    have hCT0 : 0 ≤ CT := add_nonneg (mul_nonneg hb0 (by linarith)) (mul_nonneg (mul_nonneg hbL hc1) hK0)
    -- the functions of states
    set Sf : State V → ℝ := ∑ t ∈ range (T + 1), om ^ t • (fun s' : State V => H t s'.1) with hSf
    set Rf : State V → ℝ := CT • (fun _ : State V => (1 : ℝ))
      + (cS * cD) • ∑ t ∈ range T, om ^ t • ∑ f, j t f • Psi G lam mu Es L amax f with hRf
    have hSfa : ∀ s', Sf s' = ∑ t ∈ range (T + 1), om ^ t * H t s'.1 := fun s' => by
      simp only [hSf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hRfa : ∀ s', Rf s' = CT + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * Psi G lam mu Es L amax f s' :=
      fun s' => by
        simp only [hRf, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_one]
    have hIH : ∀ s', Inv Good L s' → 1 ≤ s'.1.card → s'.1.card < L → Sf s' ≤ Rf s' := by
      intro s' h1 h2 h3
      rw [hSfa, hRfa]
      exact ih s' h1 h2 h3
    have hBE' := hBE s.1
    have hQmono : Q G lam E L Sf s ≤ Q G lam E L Rf s :=
      Q_mono hlam0.le hE0 hBE' (hIH s hs hA1 hAL)
        (fun p hp h1 h2 => hIH _ (inv_minus hGoodStep hs hp) h1 h2)
        (fun p hp h1 h2 => hIH _ (inv_plus hGoodStep hs hp h2) h1 h2)
    have hQS : Q G lam E L Sf s = ∑ t ∈ range (T + 1), om ^ t * Q G lam E L (fun s' => H t s'.1) s := by
      simp only [hSf, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hQR : Q G lam E L Rf s = CT * Q G lam E L (fun _ => 1) s
        + cS * cD * ∑ t ∈ range T, om ^ t * ∑ f, j t f * Q G lam E L (Psi G lam mu Es L amax f) s := by
      simp only [hRf, map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hQ1 := Q_one_le (G := G) (L := L) hlam0.le hE0 s
    -- one step at each time
    set B : ℝ := ((bd G s.1).card : ℝ) with hB
    have hB1 : (1 : ℝ) ≤ B := by rw [hB]; exact_mod_cast hBpos s.1 hA1 hAL
    have hun : ∀ t ∈ range (T + 1), om ^ (t + 1) * H (t + 1) s.1 ≤ om ^ (t + 1) *
        (Q G lam E L (fun s' => H t s'.1) s + lam * bL * B / (2 * E)
          + cS * cD * ∑ f, j t f * sig G E f s) := fun t _ =>
      mul_le_mul_of_nonneg_left (unroll_one hE0 hlam0.le hbL hcS hHempty hHL hstep hGoodD hGoodStep t
        hs.1 hA1 hAL) (pow_nonneg hom0 _)
    have hsum := sum_le_sum hun
    rw [sum_shift om (lam * bL * B / (2 * E)) (cS * cD) (fun t => Q G lam E L (fun s' => H t s'.1) s)
      (fun t => ∑ f, j t f * sig G E f s) T, ← hQS] at hsum
    -- sources
    have hPsi : ∀ f, om * sig G E f s + om * Q G lam E L (Psi G lam mu Es L amax f) s
        ≤ Psi G lam mu Es L amax f s := fun f =>
      Psi_step hdeg hlam0 hlam1 hmu0 hmu hE0 hEs ha f hA1 hs.2.1 hs.2.2 (hBpos s.1 hA1 hAL)
        (hcut s.1 hA1 hAL)
    have hQPsi : ∀ f, 0 ≤ Q G lam E L (Psi G lam mu Es L amax f) s := fun f =>
      Q_nonneg hlam0.le hE0 hBE' (Psi_nonneg hdeg hlam0 hlam1 hmu0 hmu hEs ha f)
    have hsrc := source_le j (fun f => Psi G lam mu Es L amax f s)
      (fun f => Q G lam E L (Psi G lam mu Es L amax f) s) (fun f => sig G E f s) hom0 hj hPsi hQPsi T
    have hsrc' := mul_le_mul_of_nonneg_left hsrc (mul_nonneg hcS hcD)
    -- constants
    have hconst := const_step (K := K) hlam0 hlam1 hmu0 hmu' hE0 hEs hb0 hbL (hcut s.1 hA1 hAL)
    have hKs : ∑ t ∈ range (T + 1 + 1), om ^ t = 1 + om * K := by
      rw [sum_range_succ', hK, mul_sum]
      simp only [pow_zero, pow_succ]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    have hQ1' := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hom0 hCT0)
    have hH0 := hHinit s.1 hAL
    rw [sum_range_succ', hKs]
    simp only [pow_zero, one_mul]
    rw [hQR] at hQmono
    have hom_def : om = 1 + mu / Es := rfl
    rw [← hom_def] at hconst
    have e1 : (1 - lam) * B / E = (1 - lam) * ((bd G s.1).card : ℝ) / E := by rw [hB]
    rw [← e1] at hQ1'
    have hQm' := mul_le_mul_of_nonneg_left hQmono hom0
    rw [← hK] at hsum
    rw [hCT] at hQm' hQ1'
    linarith [hsum, hQm', hsrc', hconst, hQ1', hH0]

end StrongKDesign.SetChain
