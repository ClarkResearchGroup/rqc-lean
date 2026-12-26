import Designs.KCopies.Step3RegionsToAll.WeightedFamily
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Entropy decay in the sectors with both kinds of copies, at a rate linear in `k`

The argument of `Step7SetProcess/MixedDecay.lean` and `Step7SetProcess/Mixed.lean` with two sharper inputs: the static
bound of a block is linear in `k` (`sum_latIndepCE_blocks_le`, coefficient `a = pkA q k Δ`), and the Haar average on all
sites is compared with the blocks at constant `2` (`haarCE_le_family_mix_sharp`).

## Main results

* `pkMix_static`, `pkMix_decay_of_family_cap`: the static bound and the decay for an abstract weighted family of blocks;
* `pkMix_term1`, `pkMix_term2`: each of the two remainder terms is at most `t/2`;
* **`Drel_mixed_le_of_cap`**: a positive definite state whose Bell weights on at most `pkL` sites stay below `3 u_S` is
  within relative entropy `t` of Haar after `pkDecay` random edges.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-! ## Decay for an abstract family of blocks -/

section Family

open Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The static bound with the entropy production of one step, at the cost `(locC q Δ / 2) k a_max` of a block:
`sd_static` with `sum_latIndepCE_blocks_le` in place of `static_blocks`. -/
theorem pkMix_static {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) (hE : 0 < reE G) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ} (hmin : ∀ i, amin ≤ (A i).card)
    (hmax : ∀ i, (A i).card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      ell0 * (locC q Δ / 2 * k * amax) * (reE G : ℝ) * (Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) -
        Rqc.Drel (avgGateCEw (r + 1) (r' + 1) α (reW G) σ)
          (haarCE (r + 1) (r' + 1) α (avgGateCEw (r + 1) (r' + 1) α (reW G) σ))) +
        lem7C q r r' amax * ∑ i, w i * bellH α sdR (A i) σ := by
  have h1 := sum_latIndepCE_blocks_le w A Γ G hq hΔ hgap hpk one_le_sdR hw hconn hne hsub hmin hmax hd hmult hσ htr
  have h2 := Drel_haarCE_avgGateCEw_le (r + 1) (r' + 1) α (reW G) (reW_nonneg G) (sum_reW hE) hσ htr
  have hc : 0 ≤ ell0 * (locC q Δ / 2 * k * amax) * (reE G : ℝ) :=
    mul_nonneg (mul_nonneg hell0 (mul_nonneg (mul_nonneg (div_nonneg (locC_nonneg (by omega) Δ) zero_le_two)
      (Nat.cast_nonneg k)) (Nat.cast_nonneg amax))) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (by linarith : gAvgW (r + 1) (r' + 1) α (reW G) σ ≤
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) - Rqc.Drel (avgGateCEw (r + 1) (r' + 1) α (reW G) σ)
      (haarCE (r + 1) (r' + 1) α (avgGateCEw (r + 1) (r' + 1) α (reW G) σ))) hc
  have e : ell0 * (locC q Δ / 2 * k * amax) * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) =
      ell0 * (locC q Δ / 2 * k * amax) * (reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ := by ring
  linarith

/-- **Decay of the relative entropy from a cap on the Bell weights**, for a weighted family of blocks: the statement and
proof of `qsec_decay_of_family_cap` with the cost `(locC q Δ / 2) k a_max` of a block and with the constant `2` in the
comparison of the Haar average with the blocks. -/
theorem pkMix_decay_of_family_cap (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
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
    (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    {L : ℕ} (haL : amax < L) (hLn : L ≤ n)
    (Es : ℝ) (hEs : 1 ≤ Es)
    (hcut : ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < L → (reE G : ℝ) ≤ Es * (SetChain.bd G A).card)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a * Es = ell0 * (locC q Δ / 2 * k * amax) * (reE G : ℝ))
    {σ₀ : LatM} (hσ₀ : σ₀.PosDef) (htr₀ : σ₀.trace.re = 1)
    (hcap : ∀ t (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) t σ₀).trace.re ≤ 3 * bellU q S)
    {mu : ℝ} (hmu0 : 0 < mu) (hmu : mu ≤ 1 / 40)
    (hsmall2 : a * 2 * mu ≤ 1 / 4)
    (hsmall1 : lem7C q r r' amax * (1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ *
      (SetChain.countConst (stepLam q (1 / 8)) * ell0 * amax)) * (1 / ω)) ≤ 1 / 4) (T : ℕ) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) T σ₀)
        (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) T σ₀)) ≤
      2 * 2 * (a * Es *
          Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)
            (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)) +
          lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
            (sdB q k r r' * Es / (1 - stepLam q (1 / 8) - mu))))) /
          (1 + mu / Es) ^ T
        + 2 * 2 * lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) *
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
  have hstatic := fun t => pkMix_static w A Γ G hq hΔ hgap hrk hE hw hconnB hne hsub hmin hmax hd hell0 hmult
    (hσ t) (htr t)
  refine SetChain.setChain_decay_cut (lam := stepLam q (1 / 8)) (mu := mu) (L := L) (amax := amax)
    (b0 := sdB q k r r') (bL := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) (cS := sdCS q k r r')
    (cD := lcF q k Δ) (ell0 := ell0) (a := a) (β := lem7C q r r' amax)
    (C0 := 2) (cJ := 1 / ω) (qf := 1 / (q : ℝ) ^ amin) G hconn (reE G : ℝ)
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
    (by norm_num) (one_div_pos.mpr hω).le (by positivity)
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hσ t))
    (fun t => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Drel_latIndepCE_nonneg _ (hσ t)))
    (fun t => rfl)
    (fun t => haarCE_le_family_mix_sharp w A hq hrk π hπ0 hπ1 v hM hnM ψ hψ hwψ hsubψ hw (hσ t) (htr t))
    (fun t => by
      have h := hstatic t
      rw [← annChanW_succ, ← ha] at h
      exact h)
    (fun t => sum_bellH_le_bellHq w A hw hmin hβ (by omega) hR (hσ t))
    (fun t => sum_edgeDF_le_blocks w A G (by omega) φ hφ hω hwφ hmem hw (hσ t) (htr t))
    hsmall1 hsmall2 T

end Family

/-! ## Arithmetic of the constants -/

/-- `a ≥ 5`, because `locC ≥ 8` and `k ≥ 2`. -/
theorem pkMix_five_le (hq : 2 ≤ q) (hk : 2 ≤ k) (Δ : ℝ) : 5 ≤ pkA q k Δ := by
  have hlog := rs_log_q_nonneg hq
  have hl : (8 : ℝ) ≤ locC q Δ := by
    have h : 0 ≤ 64 * (7 / 10 + 2 * Real.log q) / Δ ^ 2 := by positivity
    unfold locC
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : (1 : ℝ) ≤ ((9 * rsM q k Δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (9 * rsM q k Δ)
  have h1 : (8 : ℝ) * 2 ≤ locC q Δ * k := mul_le_mul hl hk2 (by norm_num) (by linarith)
  have h2 : (8 : ℝ) * 2 * 1 ≤ locC q Δ * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ) :=
    mul_le_mul h1 hb (by norm_num) (by linarith)
  have e : pkA q k Δ = 3 * (locC q Δ * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ)) := by
    unfold pkA
    ring
  rw [e]
  linarith

/-- The start value of the decaying quantity is positive. -/
theorem pkMix_pkZ_pos (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (Δ : ℝ) : 0 < pkZ n q k Δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := rs_log_q_nonneg hq
  have hA : 0 < pkA q k Δ := by linarith [pkMix_five_le hq hk Δ]
  have h7 := rsC7k_pos hq hk (rsM q k Δ)
  have hB := rsBk_pos hq k
  have h1 : 0 ≤ 2 * pkA q k Δ * k * Real.log q := by positivity
  have h2 : 0 < 14 * rsC7k q k (rsM q k Δ) * rsBk q k := by positivity
  have h3 : 0 < 2 * pkA q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k := by linarith
  unfold pkZ
  positivity

/-- A quantity `Z` that decays by the factor `1 + 1/(m Es)` per step is at most `t/2` after `2 Es m log (2 Z / t)`
steps. -/
theorem pkMix_decay_steps {Z t m Es : ℝ} {T : ℕ} (hZ : 0 < Z) (ht : 0 < t) (hm : 1 ≤ m) (hEs : 1 ≤ Es)
    (hT : 2 * Es * m * Real.log (2 * Z / t) ≤ T) : Z / (1 + 1 / m / Es) ^ T ≤ t / 2 := by
  have hm0 : 0 < m := by linarith
  have hE0 : 0 < Es := by linarith
  have hu0 : 0 < 1 / m / Es := by positivity
  have hu1 : 1 / m / Es ≤ 1 := by
    rw [div_le_one hE0]
    have h : 1 / m ≤ 1 := by
      rw [div_le_one hm0]
      exact hm
    linarith
  have hX : 0 < 2 * Z / t := by positivity
  have e : 2 / (1 / m / Es) = 2 * Es * m := by
    rw [div_div 1 m Es, div_div_eq_mul_div, div_one]
    ring
  have hT' : 2 / (1 / m / Es) * Real.log (2 * Z / t) ≤ T := by
    rw [e]
    exact hT
  have hmain := le_one_add_pow hu0 hu1 hX hT'
  have hpow : 0 < (1 + 1 / m / Es) ^ T := by positivity
  rw [div_le_iff₀ hpow]
  have h := (div_le_iff₀ ht).mp hmain
  generalize (1 + 1 / m / Es) ^ T = p at h ⊢
  linarith

/-- The first remainder term after `pkDecay` gates. -/
theorem pkMix_term1 {E c T : ℕ} {t : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : 0 < t)
    (hEs : 1 ≤ (E : ℝ) / rcSigma c) (hT : pkDecay n q k E c Δ t ≤ T) :
    pkZ n q k Δ / (1 + 1 / (8 * pkA q k Δ) / ((E : ℝ) / rcSigma c)) ^ T ≤ t / 2 := by
  refine pkMix_decay_steps (pkMix_pkZ_pos hn hq hk Δ) ht (by linarith [pkMix_five_le hq hk Δ]) hEs ?_
  have h1 := Nat.le_ceil (16 * pkA q k Δ * ((E : ℝ) / rcSigma c) * Real.log (2 * pkZ n q k Δ / t))
  have h2 : ((pkDecay n q k E c Δ t : ℕ) : ℝ) ≤ T := by exact_mod_cast hT
  unfold pkDecay at h2
  have e : 2 * ((E : ℝ) / rcSigma c) * (8 * pkA q k Δ) * Real.log (2 * pkZ n q k Δ / t) =
      16 * pkA q k Δ * ((E : ℝ) / rcSigma c) * Real.log (2 * pkZ n q k Δ / t) := by ring
  rw [e]
  exact h1.trans h2

/-- `(L + 1) / q^L ≤ 2 / Y` for the cutoff `L = pkL`. -/
theorem pkMix_pkL_div_le {t : ℝ} (hq : 2 ≤ q) (hY : 0 < pkY n q k Δ t) :
    ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t ≤ 2 / pkY n q k Δ t := by
  have h2 : 2 * ⌈Real.logb q (pkY n q k Δ t)⌉₊ ≤ pkL n q k Δ t := by
    unfold pkL
    have := le_max_left ⌈Real.logb q (pkY n q k Δ t)⌉₊ (5 * rsM q k Δ + 1)
    omega
  have h1 := succ_div_pow_le hq h2
  have h3 : pkY n q k Δ t ≤ (q : ℝ) ^ ⌈Real.logb q (pkY n q k Δ t)⌉₊ := pow_le_of_logb_le hq hY le_rfl
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hY h3)

/-- The second remainder term, in the form in which `rs_second_le` gives it. -/
theorem pkMix_term2 {t : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : 0 < t) :
    20 * 2 * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * (8 * pkA q k Δ) *
      (rsBk q k * ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t) ≤ t / 2 := by
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hA1 : 0 < pkA q k Δ := by linarith [pkMix_five_le hq hk Δ]
  have hA : 0 < 8 * pkA q k Δ := by linarith
  have h7 := rsC7k_pos hq hk (rsM q k Δ)
  have hB := rsBk_pos hq k
  have hYe : pkY n q k Δ t =
      80 * 2 * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * (8 * pkA q k Δ) * rsBk q k / t := by
    unfold pkY
    ring
  have hY : 0 < pkY n q k Δ t := by
    rw [hYe]
    positivity
  have hK : 0 ≤ 20 * 2 * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * (8 * pkA q k Δ) := by positivity
  have h1 : rsBk q k * ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t ≤ rsBk q k * (2 / pkY n q k Δ t) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pkMix_pkL_div_le hq hY) hB.le
  have h2 := mul_le_mul_of_nonneg_left h1 hK
  have h3 := term2_arith (by norm_num : (0 : ℝ) < 2) h7 hn0 hA hB ht
  rw [hYe] at h2
  exact h2.trans h3.le

/-! ## The blocks of a packing of spanning trees -/

section Packing

open Rqc

/-- **Entropy decay from a cap on the Bell weights**, sectors `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`. -/
theorem Drel_mixed_le_of_cap (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {t : ℝ}
    (ht : 0 < t) (hL : pkL n q k Δ t ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ₀ : σ₀.PosDef)
    (htr₀ : σ₀.trace.re = 1)
    (hcap : ∀ (u : ℕ) (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ pkL n q k Δ t →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) u σ₀).trace.re ≤ 3 * bellU q S)
    {s : ℕ} (hs : pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s σ₀)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) s σ₀)) ≤ t := by
  have hM16 := sixteen_le_rsM q k Δ
  have hLM : 9 * rsM q k Δ + 1 < pkL n q k Δ t := by
    have := ten_mul_rsM_le_pkL n q k Δ t
    omega
  have hpfM : pfW q k ≤ rsM q k Δ := by
    have := rsM_ge q k Δ
    omega
  have hnM : 2 * rsM q k Δ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ rsM q k Δ := by omega
  have hpk : (r + 1) + (r' + 1) ≤ k := by omega
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  -- the packing and its virtual paths
  set σ := rcSigma c with hσdef
  have hσ1 : 1 ≤ σ := one_le_rcSigma c
  have hσ0 : 0 < σ := rcSigma_pos c
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hTG, hcount⟩ := graphPacking_rcSigma hn2 hconn hc
  have VP : (i : Fin m) → VPath (Tr i) := fun i => Classical.choice (vPath_exists hn2 (hTr i).1)
  obtain ⟨VP0⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set Es : ℝ := (reE G : ℝ) / σ with hEsdef
  have hEs1 : 1 ≤ Es := one_le_reE_div_rcSigma hn2 hconn hc
  have hEs0 : 0 < Es := by linarith
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn2 hconn
  have hcut : ∀ A : Finset (Fin n), 1 ≤ A.card → A.card < pkL n q k Δ t →
      (reE G : ℝ) ≤ Es * (SetChain.bd G A).card := by
    intro A hA1 hAL
    have h := rcSigma_le_card_bd hconn hc A hA1 (by omega)
    rw [hEsdef, div_mul_eq_mul_div, le_div_iff₀ hσ0]
    exact mul_le_mul_of_nonneg_left h hE0.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := log_nonneg_of_two_le hq
  -- side conditions of the decay theorem
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * rsM q k Δ) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (2 * rsM q k Δ) :=
      Nat.pow_le_pow_right (by omega) (by have := rsM_ge q k Δ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by
      have h4 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      omega
    exact h3.trans (h1.trans h2)
  have hA5 := pkMix_five_le hq hk Δ
  have hA0 : 0 < pkA q k Δ := by linarith
  have hmI0 : 0 < 8 * pkA q k Δ := by linarith
  have hmu0 : 0 < 1 / (8 * pkA q k Δ) := one_div_pos.mpr hmI0
  have hmu : 1 / (8 * pkA q k Δ) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall2 : pkA q k Δ * 2 * (1 / (8 * pkA q k Δ)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hmI0]
    linarith
  have hsmall1 := small1_rs hq hk hΔ hpk
  have hMr : (0 : ℝ) < (rsM q k Δ : ℝ) := rsM_pos q k Δ
  have hsmall1' : lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ) *
      (sdCS q k r r' * lcF q k Δ * (SetChain.countConst (stepLam q (1 / 8)) * (6 / σ) *
        ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * (1 / (1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))))) ≤ 1 / 4 := by
    have e : (6 / σ) * (1 / (1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2)))) =
        6 * (1 / (1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))) := by
      field_simp
    calc _ = lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ) *
          (sdCS q k r r' * lcF q k Δ * (SetChain.countConst (stepLam q (1 / 8)) * 6 *
            ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * (1 / (1 / (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2)))) := by
          linear_combination (lem7C q r r' (9 * rsM q k Δ + 1) * (1 / (q : ℝ) ^ (2 * rsM q k Δ)) *
            (sdCS q k r r' * lcF q k Δ * SetChain.countConst (stepLam q (1 / 8)) *
              ((9 * rsM q k Δ + 1 : ℕ) : ℝ))) * e
      _ ≤ 1 / 4 := hsmall1
  have haS : pkA q k Δ * Es =
      6 / σ * (locC q Δ / 2 * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ)) * (reE G : ℝ) := by
    rw [hEsdef]
    unfold pkA
    ring
  have key := pkMix_decay_of_family_cap hq hΔ hgap hconn hn2 hpk
    (pW (G := G) (M := rsM q k Δ) π σ) (pA VP VP0 (M := rsM q k Δ)) (pE VP VP0 (M := rsM q k Δ))
    (pW_nonneg hπ0 hσ0.le)
    (connOn_pblk hM1 hnM)
    (fun i => nonempty_of_connOn (connOn_pblk hM1 hnM i)
      (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hnM i; omega)))
    (pE_subset hTG) (amin := 2 * rsM q k Δ) (amax := 9 * rsM q k Δ + 1) (two_mul_le_card_pA hM1 hnM)
    (card_pA_le hM1 hnM) (by omega) hd (ell0 := 6 / σ) (by positivity)
    (pblk_mult_le hM1 hnM hπ0 (fun i => (hTr i).2) hσ1 hcount)
    Sum.inr Sum.inr_injective (ω := 1 / (σ * (25 * ((rsM q k Δ : ℕ) : ℝ) ^ 2))) (by positivity)
    (fun z => rfl) (fun z x hx => mem_pA_of_mem_edge z hx)
    (P := Fin m) π hπ0 hπ1 (fun i => (VP i).v) hpfM hnM
    Sum.inl Sum.inl_injective (fun i s => rfl) (fun i s => pathSitesV_subset_pA hM1 hnM i s)
    hLM hL Es hEs1 hcut hA0.le haS hσ₀ htr₀ hcap hmu0 hmu hsmall2 hsmall1' s
  -- the quantities in the bound
  have hE1 : 1 ≤ reE G := reE_pos hn2 hconn
  have hEnat := add_card_edgeFinset_le_sq G
  rw [← reE_eq_card_edgeFinset G] at hEnat
  have hEn : (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by omega : reE G ≤ n ^ 2)
  have hEsE : Es ≤ (reE G : ℝ) := div_le_self hE0.le hσ1
  have hEsn : Es ≤ (n : ℝ) ^ 2 := hEsE.trans hEn
  have hWn : ∑ i, pW (G := G) (M := rsM q k Δ) π σ i ≤ (n : ℝ) ^ 2 := by
    refine (sum_pW_le hM1 hπ1 hσ1).trans ?_
    rw [← reE_eq_card_edgeFinset G]
    exact_mod_cast hEnat
  have hW0 : 0 ≤ ∑ i, pW (G := G) (M := rsM q k Δ) π σ i :=
    Finset.sum_nonneg fun i _ => pW_nonneg hπ0 hσ0.le i
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hqf0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ (2 * rsM q k Δ) := by positivity
  have hqf1 : 1 / (q : ℝ) ^ (2 * rsM q k Δ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq1
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hD : 0 < 1 - stepLam q (1 / 8) - 1 / (8 * pkA q k Δ) := by linarith
  have hD14 : 1 / (1 - stepLam q (1 / 8) - 1 / (8 * pkA q k Δ)) ≤ 14 := by
    rw [div_le_iff₀ hD]; linarith
  have hc7 := lem7C_le_rsC7k hq hpk (rsM q k Δ)
  have hc70 := lem7C_nonneg (by omega : 1 ≤ q) r r' (9 * rsM q k Δ + 1)
  have hb : sdB q k r r' ≤ rsBk q k := seed_le_rsBk hq hpk
  have hb0 := sdB_nonneg hq k r r'
  have hσ0' : (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀).PosDef :=
    posDef_annChanW _ _ α _ hw0 hw1 _ hσ₀
  have htr0 : (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact htr₀
  have hx := Drel_haarCE_le_index_n (r + 1) (r' + 1) α (by omega : 1 ≤ q) hσ0' htr0
  have hx' : Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) 0 σ₀)) ≤
      2 * (n : ℝ) * (k : ℝ) * Real.log q := by
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by
      exact_mod_cast Nat.mul_le_mul_left n hpk
    calc _ ≤ _ := hx
      _ ≤ 2 * ((n : ℝ) * k) * Real.log q :=
        mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  -- the first term
  have hT1 := rs_first_le (by norm_num : (0 : ℝ) ≤ 2) hA0.le hEs0.le hEsn hn1
    (Nat.cast_nonneg k) hlog hx' hc70 hc7 hqf0 hqf1 hW0 hWn hb0 hb hD hD14
  have hpow : 0 < (1 + 1 / (8 * pkA q k Δ) / Es) ^ s := by positivity
  have hZe : 2 * 2 * (n : ℝ) ^ 4 *
      (2 * pkA q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k) = pkZ n q k Δ := by
    unfold pkZ
    ring
  have hZ : pkZ n q k Δ / (1 + 1 / (8 * pkA q k Δ) / Es) ^ s ≤ t / 2 :=
    pkMix_term1 (E := reE G) (c := c) hn2 hq hk ht hEs1 hs
  have hT1' := (div_le_div_of_nonneg_right (hT1.trans hZe.le) hpow.le).trans hZ
  -- the second term
  have hbL0 : 0 ≤ sdB q k r r' * ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t := by positivity
  have hbL : sdB q k r r' * ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t ≤
      rsBk q k * ((pkL n q k Δ t : ℝ) + 1) / (q : ℝ) ^ pkL n q k Δ t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  have hT2 := rs_second_le (by norm_num : (0 : ℝ) ≤ 2) hc70 hc7 hqf0 hqf1 hW0 hWn hlam0 hlam9 hbL0 hbL hEs1 hEsn
    (by linarith : (1 : ℝ) ≤ 8 * pkA q k Δ)
  have hT2' := hT2.trans (pkMix_term2 hn2 hq hk ht)
  exact key.trans ((add_le_add hT1' hT2').trans (add_halves t).le)

end Packing

end StrongKDesign

end
