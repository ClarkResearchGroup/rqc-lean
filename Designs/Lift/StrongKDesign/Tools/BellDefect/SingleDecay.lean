import StrongKDesign.Tools.BellDefect.SingleStatic
import StrongKDesign.Tools.BellDefect.SeedBoundary
import StrongKDesign.Tools.BellDefect.SingleArith
import StrongKDesign.Tools.BellDefect.IvBlocks
import StrongKDesign.Tools.SetChain.Engine

/-!
# Decay of the `Q`-sector entropy for an abstract block family

Instantiates `StrongKDesign.SetChain.setChain_decay` for the trajectory
`σ t = Φ^{a+t}(mixId δ ρ₀)` of the random-edge channel on a connected graph `G`, with a weighted block family
`(w, A, Γ)` that contains edge blocks (weight `ω`) and interval blocks (weight `1`).

## Main definitions

* `sdR`, `sdB0`, `sdCS`, `sdB`: the fixed numbers `R = 2^97 - 1`, `B0 = 128 k log q`, the step constant `cS` and
  the boundary constant `b0`.

## Main results

* `sd_hstep`: the step hypothesis along the shifted trajectory.
* `sd_static`: the static bound with the entropy production of one step.
* `qsec_decay_of_family`: `x T ≤ 2 C0 (a E x 0 + β F0)/(1 + μ/E)^T + 2 C0 β F1 (1 + μ/E) E / μ`.
* `qsec_decay_of_family_cap`: the version of `qsec_decay_of_family_cut` for any positive definite initial state `σ₀` whose
  trajectory satisfies `re tr(K_S Φ^t σ₀) ≤ 3 u_S` for `1 ≤ |S| ≤ L`.
* `qsec_decay_of_family_cut`: the same as `qsec_decay_of_family` with a time scale `Es` (`E ≤ Es |∂A|` at active sets,
  `a Es = ell0 lcE E`) and interval blocks from a mixture of orders; `E` is replaced by `Es` in the decay rate and the
  first term.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-- `R = 2^97 - 1`. -/
def sdR : ℝ := 2 ^ 97 - 1

/-- `B0 = 128 k log q`. -/
def sdB0 (q k : ℕ) : ℝ := 128 * k * Real.log q

/-- The step constant `cS`. -/
def sdCS (q k r r' : ℕ) : ℝ := stepCS q r r' sdR (sdB0 q k) 36 (1 / 65)

/-- The boundary constant `b0`. -/
def sdB (q k r r' : ℕ) : ℝ := seedC1 q r r' sdR (sdB0 q k) + seedC2 (sdB0 q k) 36

theorem one_le_sdR : (1 : ℝ) ≤ sdR := by unfold sdR; norm_num

theorem sdB0_nonneg {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 0 ≤ sdB0 q k := by
  unfold sdB0
  have := log_nonneg_of_two_le hq
  positivity

theorem sdCS_nonneg {q : ℕ} (hq : 2 ≤ q) (k r r' : ℕ) : 0 ≤ sdCS q k r r' := by
  unfold sdCS stepCS
  have := log_nonneg_of_two_le hq
  have := bellK0_pos r r'
  have := sdB0_nonneg hq k
  have := one_le_sdR
  have h1 : 0 ≤ (1 + sdR) * (3 + 8 * bellK0 r r' * Real.log q) := by
    apply mul_nonneg <;> positivity
  have h2 : 0 ≤ sdB0 q k * 36 * (1 + 1 / (1 / 65 : ℝ)) * (2 + 1 / 65) := by positivity
  linarith

theorem sdB_nonneg {q : ℕ} (hq : 2 ≤ q) (k r r' : ℕ) : 0 ≤ sdB q k r r' := by
  unfold sdB
  have h1 := seedC1_nonneg (r := r) (r' := r') (by omega : 1 ≤ q) (by linarith [one_le_sdR]) (sdB0_nonneg hq k)
  have h2 := seedC2_nonneg (sdB0_nonneg hq k) (by norm_num : (0 : ℝ) ≤ 36)
  linarith

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The step hypothesis of `setChain_decay` along `t ↦ Φ^{a+t} ρ0`. -/
theorem sd_hstep (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < reE G) {ρ0 : LatM} (hρ0 : ρ0.PosDef) (a L : ℕ) (H D : ℕ → Finset (Fin n) → ℝ)
    (hH : ∀ s A, H s A =
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0))
    (hD : ∀ s S, D s S = Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) (a + s) ρ0))) :
    ∀ s A, 1 ≤ A.card → A.card < L →
      H (s + 1) A ≤ (1 - (SetChain.bd G A).card / (reE G : ℝ)) * H s A
        + stepLam q (1 / 8) / (2 * (reE G : ℝ)) *
            ∑ p ∈ SetChain.bd G A, (H s (A.erase p.1) + H s (insert p.2 A))
        + sdCS q k r r' / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, D s (insert p.2 A) := by
  have hpd := posDef_annChanW (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) a hρ0
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hlog := log_nonneg_of_two_le hq
  have hB0 : 16 * bellK0 r r' * Real.log q ≤ 1 / 8 * sdB0 q k := by
    unfold sdB0
    nlinarith
  refine bellHq_hstep hq (by linarith [one_le_sdR]) (m := 96) (by norm_num) (by unfold sdR; norm_num)
    (t := 1 / 65) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB0 G hE
    hpd H D (fun s A => by rw [hH, annChanW_add]) (fun s S => by rw [hD, annChanW_add]) L

/-- The static bound with the entropy production of one step. -/
theorem sd_static {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) (hE : 0 < reE G) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ} (hmin : ∀ i, amin ≤ (A i).card)
    (hmax : ∀ i, (A i).card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      ell0 * lcE q k Δ amax * (reE G : ℝ) * (Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) -
        Rqc.Drel (avgGateCEw (r + 1) (r' + 1) α (reW G) σ)
          (haarCE (r + 1) (r' + 1) α (avgGateCEw (r + 1) (r' + 1) α (reW G) σ))) +
        lem7C q r r' amax * ∑ i, w i * bellH α sdR (A i) σ := by
  have h1 := static_blocks w A Γ G hq hΔ hgap hpk one_le_sdR hw hconn hne hsub hmin hmax hd hmult hσ htr
  have h2 := Drel_haarCE_avgGateCEw_le (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) hσ htr
  have hc : 0 ≤ ell0 * lcE q k Δ amax * (reE G : ℝ) :=
    mul_nonneg (mul_nonneg hell0 (lcE_nonneg (by omega) k hΔ amax)) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : gAvgW (r + 1) (r' + 1) α (reW G) σ ≤
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) - Rqc.Drel (avgGateCEw (r + 1) (r' + 1) α (reW G) σ)
      (haarCE (r + 1) (r' + 1) α (avgGateCEw (r + 1) (r' + 1) α (reW G) σ))) hc
  have e : ell0 * lcE q k Δ amax * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) =
      ell0 * lcE q k Δ amax * (reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ := by ring
  linarith

/-- **Decay of the `Q`-sector entropy for an abstract block family.** -/
theorem qsec_decay_of_family (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hn2 : 2 ≤ n)
    (hrk : (r + 1) + (r' + 1) ≤ k)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax) (hamin : 1 ≤ amin)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    (v : Fin n ≃ Fin n) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ s, w (ψ s) = 1)
    (hsubψ : ∀ s : Fin (ivN n M), pathSitesV v (ivLo M s) (ivHi n M s) ⊆ A (ψ s))
    {L : ℕ} (haL : amax < L) (hLn : L ≤ n)
    {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 η) (hη : η ≤ 1 / (q : ℝ) ^ (2 * L))
    {ρ₀ : LatM} (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu ≤ 1 / 40)
    (hsmall2 : ell0 * lcE q k Δ amax * (pfGamma * (3 * M)) * mu ≤ 1 / 4)
    (hsmall1 : lem7C q r r' amax * (1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ *
      (SetChain.countConst (stepLam q (1 / 8)) * ell0 * amax)) * (1 / ω)) ≤ 1 / 4) (T : ℕ) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + T) (Rqc.mixId δ ρ₀))
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + T) (Rqc.mixId δ ρ₀))) ≤
      2 * (pfGamma * (3 * M)) * (ell0 * lcE q k Δ amax * (reE G : ℝ) *
          Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀))
            (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + 0) (Rqc.mixId δ ρ₀))) +
          lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (sdB q k r r' * (reE G : ℝ) / (1 - stepLam q (1 / 8) - mu))))) /
          (1 + mu / (reE G : ℝ)) ^ T
        + 2 * (pfGamma * (3 * M)) * lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (stepLam q (1 / 8) * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) /
              (2 * (1 - stepLam q (1 / 8)))))) * (1 + mu / (reE G : ℝ)) * (reE G : ℝ) / mu := by
  have hE : 0 < reE G := reE_pos hn2 hconn
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  have hpdδ : (Rqc.mixId δ ρ₀).PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 (by linarith)
  have hσ : ∀ t, (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)).PosDef :=
    fun t => posDef_annChanW _ _ α _ hw0 hw1 _ hpdδ
  have htr : ∀ t, (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)).trace.re = 1 := by
    intro t
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hlog := log_nonneg_of_two_le hq
  -- an index of the family, from an edge of `G`
  have hEne : G.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, ← reE_eq_card_edgeFinset]
    exact hE
  obtain ⟨z0, hz0⟩ := hEne
  have hamax : 1 ≤ amax := hamin.trans ((hmin (φ ⟨z0, hz0⟩)).trans (hmax _))
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hβ : ∀ m, 0 ≤ stepBeta (sdB0 q k) 36 m := stepBeta_nonneg hB0 (by norm_num)
  have hj : ∀ t z, 0 ≤ (if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)) z else 0) := by
    intro t z
    split_ifs
    · exact edgeDF_nonneg _ _ α (hσ t) (htr t) z
    · exact le_rfl
  have hstatic := fun t => sd_static w A Γ G hq hΔ hgap hrk hE hw hconnB hne hsub hmin hmax hd hell0 hmult
    (hσ t) (htr t)
  refine SetChain.setChain_decay (lam := stepLam q (1 / 8)) (mu := mu) (L := L) (amax := amax)
    (b0 := sdB q k r r') (bL := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) (cS := sdCS q k r r')
    (cD := lcF q k Δ) (ell0 := ell0) (a := ell0 * lcE q k Δ amax) (β := lem7C q r r' amax)
    (C0 := pfGamma * (3 * M)) (cJ := 1 / ω) (qf := 1 / (q : ℝ) ^ amin) G hconn (reE G : ℝ)
    (by exact_mod_cast reE_eq_card_edgeFinset G)
    hlam0 (by linarith) hmu0.le ((hmu.trans (one_div_forty_le hlam0.le hlam9)))
    hamax haL (by rw [Fintype.card_fin]; exact hLn)
    (fun t S => bellHq α sdR (stepBeta (sdB0 q k) 36) S
      (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)))
    (fun t S => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))))
    (fun t z => if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)) z else 0)
    (sdB_nonneg hq k r r')
    (div_nonneg (mul_nonneg (sdB_nonneg hq k r r') (by positivity)) (by positivity))
    (sdCS_nonneg hq k r r') (lcF_nonneg (by omega) k hΔ)
    (fun t => bellHq_annChanW_empty (by omega) hR _ G hE hpdδ (a + t))
    (fun S hS => bellHq_seed_le_const hq hw0 hw1 hW 0 hρ₀ hQ hδ0 hδ1 hη hδL hR hB0 (by norm_num) S hS.le)
    (fun t S hS => bellHq_seed_le_top hq hw0 hw1 hW t hρ₀ hQ hδ0 hδ1 hη hδL hR hB0 (by norm_num) S hS)
    (sd_hstep hq hrk G hE hpdδ a L _ _ (fun _ _ => rfl) (fun _ _ => rfl))
    (fun Γ' S => GoodSet G Γ' S ∧ Γ'.Nonempty)
    (fun t Γ' S hG => by
      obtain ⟨⟨hsub', U, hU, hSU⟩, hne'⟩ := hG
      exact Drel_latIndepCE_le_good G hq hΔ hgap hrk hsub' hU hne' hSU (hσ t) (htr t))
    (fun Γ' S p hG hp => by
      obtain ⟨h1, h2⟩ := goodSet_step hG.1 hp
      exact ⟨⟨h1, Finset.insert_nonempty _ _⟩, ⟨h2, Finset.insert_nonempty _ _⟩⟩)
    hj w A Γ hw (fun i => hamin.trans (hmin i)) hmax
    (fun i => ⟨⟨hsub i, A i, hconnB i, subset_rfl⟩, hne i⟩)
    (fun i => goodSet_inc (hsub i) (hconnB i)) hmult hmu0
    (x := fun t => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))))
    (y := fun t => ∑ i, w i * Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))
      (latIndepCE (r + 1) (r' + 1) α (A i) (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))))
    (P := fun t => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀))) -
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + (t + 1)) (Rqc.mixId δ ρ₀))
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + (t + 1)) (Rqc.mixId δ ρ₀))))
    (Z := fun t => ∑ i, w i * bellH α sdR (A i)
      (annChanW (r + 1) (r' + 1) α (reW G) (a + t) (Rqc.mixId δ ρ₀)))
    (mul_nonneg hell0 (lcE_nonneg (by omega) k hΔ amax)) (lem7C_nonneg (by omega) r r' amax)
    (mul_nonneg (Real.exp_pos _).le (by positivity)) (one_div_pos.mpr hω).le (by positivity)
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hσ t))
    (fun t => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Drel_latIndepCE_nonneg _ (hσ t)))
    (fun t => rfl)
    (fun t => haarCE_le_family w A hq hrk v hM hnM ψ hψ hwψ hsubψ hw (hσ t) (htr t))
    (fun t => by
      have h := hstatic t
      rw [← annChanW_succ] at h
      exact h)
    (fun t => sum_bellH_le_bellHq w A hw hmin hβ (by omega) hR (hσ t))
    (fun t => sum_edgeDF_le_blocks w A G (by omega) φ hφ hω hwφ hmem hw (hσ t) (htr t))
    hsmall1 hsmall2 T

/-- **Decay of the `Q`-sector entropy from a cap on the Bell weights**, with a separate time scale `Es`: `σ₀` is a
positive definite state of trace one whose trajectory satisfies `re tr(K_S Φ^t σ₀) ≤ 3 u_S` for `1 ≤ |S| ≤ L`. The
interval blocks come from a mixture of orders (`haarCE_le_family_mix`), every active set has `E ≤ Es |∂A|`, and the
static coefficient `ell0 lcE E` is written `a Es`. -/
theorem qsec_decay_of_family_cap (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hn2 : 2 ≤ n)
    (hrk : (r + 1) + (r' + 1) ≤ k)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax) (hamin : 1 ≤ amin)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1)
    (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    {L : ℕ} (haL : amax < L) (hLn : L ≤ n)
    (Es : ℝ) (hEs : 1 ≤ Es)
    (hcut : ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < L → (reE G : ℝ) ≤ Es * (SetChain.bd G A).card)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a * Es = ell0 * lcE q k Δ amax * (reE G : ℝ))
    {σ₀ : LatM} (hσ₀ : σ₀.PosDef) (htr₀ : σ₀.trace.re = 1)
    (hcap : ∀ t (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) t σ₀).trace.re ≤ 3 * bellU q S)
    {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu ≤ 1 / 40)
    (hsmall2 : a * (pfGamma * (3 * M)) * mu ≤ 1 / 4)
    (hsmall1 : lem7C q r r' amax * (1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ *
      (SetChain.countConst (stepLam q (1 / 8)) * ell0 * amax)) * (1 / ω)) ≤ 1 / 4) (T : ℕ) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) T σ₀)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) T σ₀)) ≤
      2 * (pfGamma * (3 * M)) * (a * Es *
          Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)
            (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)) +
          lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (sdB q k r r' * Es / (1 - stepLam q (1 / 8) - mu))))) /
          (1 + mu / Es) ^ T
        + 2 * (pfGamma * (3 * M)) * lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (stepLam q (1 / 8) * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) /
              (2 * (1 - stepLam q (1 / 8)))))) * (1 + mu / Es) * Es / mu := by
  have hE : 0 < reE G := reE_pos hn2 hconn
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  have hσ : ∀ t, (annChanW (r + 1) (r' + 1) α (reW G) t σ₀).PosDef :=
    fun t => posDef_annChanW _ _ α _ hw0 hw1 _ hσ₀
  have htr : ∀ t, (annChanW (r + 1) (r' + 1) α (reW G) t σ₀).trace.re = 1 := by
    intro t
    rw [trace_annChanW _ _ α _ hw1]
    exact htr₀
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hlog := log_nonneg_of_two_le hq
  -- an index of the family, from an edge of `G`
  have hEne : G.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, ← reE_eq_card_edgeFinset]
    exact hE
  obtain ⟨z0, hz0⟩ := hEne
  have hamax : 1 ≤ amax := hamin.trans ((hmin (φ ⟨z0, hz0⟩)).trans (hmax _))
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hβ : ∀ m, 0 ≤ stepBeta (sdB0 q k) 36 m := stepBeta_nonneg hB0 (by norm_num)
  have hj : ∀ t z, 0 ≤ (if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) t σ₀) z else 0) := by
    intro t z
    split_ifs
    · exact edgeDF_nonneg _ _ α (hσ t) (htr t) z
    · exact le_rfl
  have hstatic := fun t => sd_static w A Γ G hq hΔ hgap hrk hE hw hconnB hne hsub hmin hmax hd hell0 hmult
    (hσ t) (htr t)
  refine SetChain.setChain_decay_cut (lam := stepLam q (1 / 8)) (mu := mu) (L := L) (amax := amax)
    (b0 := sdB q k r r') (bL := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) (cS := sdCS q k r r')
    (cD := lcF q k Δ) (ell0 := ell0) (a := a) (β := lem7C q r r' amax)
    (C0 := pfGamma * (3 * M)) (cJ := 1 / ω) (qf := 1 / (q : ℝ) ^ amin) G hconn (reE G : ℝ)
    (by exact_mod_cast reE_eq_card_edgeFinset G)
    hlam0 (by linarith) hmu0.le ((hmu.trans (one_div_forty_le hlam0.le hlam9)))
    hamax haL (by rw [Fintype.card_fin]; exact hLn) Es hEs hcut
    (fun t S => bellHq α sdR (stepBeta (sdB0 q k) 36) S
      (annChanW (r + 1) (r' + 1) α (reW G) t σ₀))
    (fun t S => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)
      (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)))
    (fun t z => if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) t σ₀) z else 0)
    (sdB_nonneg hq k r r')
    (div_nonneg (mul_nonneg (sdB_nonneg hq k r r') (by positivity)) (by positivity))
    (sdCS_nonneg hq k r r') (lcF_nonneg (by omega) k hΔ)
    (fun t => bellHq_annChanW_empty (by omega) hR _ G hE hσ₀ t)
    (fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | hne'
      · exact (bellHq_annChanW_empty (by omega) hR _ G hE hσ₀ 0).trans_le (sdB_nonneg hq k r r')
      · exact bellHq_cap_le_const hq hR hB0 (by norm_num) S (hσ 0) (htr 0)
          (hcap 0 S (Finset.card_pos.mpr hne') hS.le))
    (fun t S hS => bellHq_cap_le_top hq hR hB0 (by norm_num) S hS (hσ t) (htr t)
      (hcap t S (by omega) hS.le))
    (sd_hstep hq hrk G hE hσ₀ 0 L
      (fun t S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (annChanW (r + 1) (r' + 1) α (reW G) t σ₀))
      (fun t S => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)
        (latIndepCE (r + 1) (r' + 1) α S (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)))
      (fun s _ => by rw [Nat.zero_add]) (fun s _ => by rw [Nat.zero_add]))
    (fun Γ' S => GoodSet G Γ' S ∧ Γ'.Nonempty)
    (fun t Γ' S hG => by
      obtain ⟨⟨hsub', U, hU, hSU⟩, hne'⟩ := hG
      exact Drel_latIndepCE_le_good G hq hΔ hgap hrk hsub' hU hne' hSU (hσ t) (htr t))
    (fun Γ' S p hG hp => by
      obtain ⟨h1, h2⟩ := goodSet_step hG.1 hp
      exact ⟨⟨h1, Finset.insert_nonempty _ _⟩, ⟨h2, Finset.insert_nonempty _ _⟩⟩)
    hj w A Γ hw (fun i => hamin.trans (hmin i)) hmax
    (fun i => ⟨⟨hsub i, A i, hconnB i, subset_rfl⟩, hne i⟩)
    (fun i => goodSet_inc (hsub i) (hconnB i)) hmult hmu0
    (x := fun t => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)))
    (y := fun t => ∑ i, w i * Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)
      (latIndepCE (r + 1) (r' + 1) α (A i) (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)))
    (P := fun t => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) t σ₀)) -
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (t + 1) σ₀)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (t + 1) σ₀)))
    (Z := fun t => ∑ i, w i * bellH α sdR (A i)
      (annChanW (r + 1) (r' + 1) α (reW G) t σ₀))
    ha0 (lem7C_nonneg (by omega) r r' amax)
    (mul_nonneg (Real.exp_pos _).le (by positivity)) (one_div_pos.mpr hω).le (by positivity)
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hσ t))
    (fun t => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Drel_latIndepCE_nonneg _ (hσ t)))
    (fun t => rfl)
    (fun t => haarCE_le_family_mix w A hq hrk π hπ0 hπ1 v hM hnM ψ hψ hwψ hsubψ hw (hσ t) (htr t))
    (fun t => by
      have h := hstatic t
      rw [← annChanW_succ, ← ha] at h
      exact h)
    (fun t => sum_bellH_le_bellHq w A hw hmin hβ (by omega) hR (hσ t))
    (fun t => sum_edgeDF_le_blocks w A G (by omega) φ hφ hω hwφ hmem hw (hσ t) (htr t))
    hsmall1 hsmall2 T

/-- **Decay of the `Q`-sector entropy, with a separate time scale `Es`**: the interval blocks come from a
mixture of orders (`haarCE_le_family_mix`), every active set has `E ≤ Es |∂A|`, and the static coefficient
`ell0 lcE E` is written `a Es`. -/
theorem qsec_decay_of_family_cut (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hn2 : 2 ≤ n)
    (hrk : (r + 1) + (r' + 1) ≤ k)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax) (hamin : 1 ≤ amin)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1)
    (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    {L : ℕ} (haL : amax < L) (hLn : L ≤ n)
    (Es : ℝ) (hEs : 1 ≤ Es)
    (hcut : ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < L → (reE G : ℝ) ≤ Es * (SetChain.bd G A).card)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a * Es = ell0 * lcE q k Δ amax * (reE G : ℝ))
    {a0 : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q (reW G) a0) 1 1 η) (hη : η ≤ 1 / (q : ℝ) ^ (2 * L))
    {ρ₀ : LatM} (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu ≤ 1 / 40)
    (hsmall2 : a * (pfGamma * (3 * M)) * mu ≤ 1 / 4)
    (hsmall1 : lem7C q r r' amax * (1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ *
      (SetChain.countConst (stepLam q (1 / 8)) * ell0 * amax)) * (1 / ω)) ≤ 1 / 4) (T : ℕ) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a0 + T) (Rqc.mixId δ ρ₀))
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a0 + T) (Rqc.mixId δ ρ₀))) ≤
      2 * (pfGamma * (3 * M)) * (a * Es *
          Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a0 + 0) (Rqc.mixId δ ρ₀))
            (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a0 + 0) (Rqc.mixId δ ρ₀))) +
          lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (sdB q k r r' * Es / (1 - stepLam q (1 / 8) - mu))))) /
          (1 + mu / Es) ^ T
        + 2 * (pfGamma * (3 * M)) * lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (stepLam q (1 / 8) * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) /
              (2 * (1 - stepLam q (1 / 8)))))) * (1 + mu / Es) * Es / mu := by
  have hE : 0 < reE G := reE_pos hn2 hconn
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW hE
  have hpdδ : (Rqc.mixId δ ρ₀).PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 (by linarith)
  have htr₀ : (annChanW (r + 1) (r' + 1) α (reW G) a0 (Rqc.mixId δ ρ₀)).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  have h := qsec_decay_of_family_cap hq hΔ hgap hconn hn2 hrk w A Γ hw hconnB hne hsub hmin hmax hamin hd hell0
    hmult φ hφ hω hwφ hmem π hπ0 hπ1 v hM hnM ψ hψ hwψ hsubψ haL hLn Es hEs hcut ha0 ha
    (posDef_annChanW _ _ α _ hw0 hw1 a0 hpdδ) htr₀
    (fun t S _ hS => by
      rw [← annChanW_add]
      exact re_trace_bellK_seed_le hq hw0 hw1 hW t hρ₀ hQ hδ0 hδ1 hη hδL S hS)
    hmu0 hmu hsmall2 hsmall1 T
  simp only [annChanW_add]
  exact h

end StrongKDesign

end
