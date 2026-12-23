import StrongKDesign.Middle.ArbBase
import StrongKDesign.Middle.Lemma52
import StrongKDesign.Middle.MixedDischarge
import StrongKDesign.RandomEdge.MatchedLog.Growth
import StrongKDesign.RandomEdge.MatchedLog.SingleQSector
import StrongKDesign.Tools.BellDefect.PackFamily
import StrongKDesign.Tools.BellDefect.SweepConst

/-!
# The `Q` sectors along consecutive sweeps of a connected graph

The windows are consecutive graph sweeps (`GraphSweep G g`) of a connected graph `G`. The abstract decay theorem
`qsec_decay_of_family_sweep` (`Tools/BellDefect/SweepDecay.lean`) is applied to one family of blocks
(`Tools/BellDefect/PackFamily.lean` with a single edge list, the edges of `G`): the interval blocks of a virtual path
of `G`, and one block per edge. Its cap on the Bell weights comes from the seed: after a seed of small `(1,1)` error
and any later gates, a pair of a `Q`-supported state has weight at most `q^{−2|S|} + η` on a set `S`.

## Main results

* `Drel_latIndepCE_le_index`: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`;
* `qsec_sweep_of_cap`: the bound `midTmin k θ` after `gsNQ` windows, for a positive definite state with capped weights;
* **`qsecLe_sweep`**: `QSecLe` after a seed with `(1,1)` error `gsEtaQ` and `gsNQ` consecutive graph sweeps.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## The index bound of the independent twirl -/

/-- **Index bound of the independent twirl**: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`. -/
theorem Drel_latIndepCE_le_index (hq : 1 ≤ q) {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α A ρ) ≤ 2 * ((p + p' : ℕ) : ℝ) * (A.card : ℝ) * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := posSemidef_smul_latIndepCE_sub (q := q) (p := p) (p' := p') (α := α) A hρ.posSemidef
  have hc : (0 : ℝ) < ((q ^ A.card : ℕ) : ℝ) ^ (2 * (p + p')) := by positivity
  refine (Rqc.Drel_le_log_of_posSemidef hρ.posSemidef htr
    ((isCondExp_latIndepCE (q := q) p p' α A).posDef hρ) hc h).trans (le_of_eq ?_)
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

/-! ## The decay bound with explicit constants -/

/-- **The `Q`-sector bound from a cap on the Bell weights.** Along consecutive graph sweeps of a connected graph, if
`gsL ≤ n` and the weights of `K_S`, `1 ≤ |S| ≤ gsL`, are at most `3 u_S` at every time, then after `gsNQ` windows the
relative entropy to the global twirl is at most `midTmin k θ`. -/
theorem qsec_sweep_of_cap (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hθ : 0 < θ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {r r' : ℕ}
    (hpk : (r + 1) + (r' + 1) ≤ k) (hL : gsL n q k g Δ θ ≤ n) {Bs : ℕ → List (Edge n)}
    (hB : ∀ t, GraphSweep G g (Bs t)) {α : Type} [Fintype α] [DecidableEq α]
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ t, ∀ i ≤ (Bs t).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ gsL n q k g Δ θ →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re ≤ 3 * bellU q S)
    {T : ℕ} (hT : gsNQ n q k g Δ θ ≤ T) (hT1 : 1 ≤ T) :
    swX (r + 1) (r' + 1) α Bs ρ₀ T ≤ midTmin k θ := by
  have hM16 := sixteen_le_gsM q k g Δ
  have hLM := amax_lt_gsL n q k g Δ θ
  have hnM : 2 * gsM q k g Δ ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hM1 : 1 ≤ gsM q k g Δ := by omega
  have hq1' : 1 ≤ q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1'
  have hlog := rs_log_q_nonneg hq
  -- one edge list, the edges of `G`
  obtain ⟨VP0⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set Tr : Fin 1 → List (Edge n) := fun _ => (gEdges G).toList with hTr
  set VP : ∀ i, VPath (Tr i) := fun _ => VP0
  set π : Fin 1 → ℝ := fun _ => 1 with hπ
  have hπ0 : ∀ i, 0 ≤ π i := fun _ => zero_le_one
  have hπ1 : ∑ i, π i = 1 := by simp [hπ]
  have hnd : ∀ i, (Tr i).Nodup := fun _ => Finset.nodup_toList _
  have hTG : ∀ i, ∀ e ∈ Tr i, G.Adj e.1.1 e.1.2 := fun _ e he => (mem_gEdges.1 (Finset.mem_toList.1 he)).2
  have hcount : ∀ e : Edge n, ∑ i, π i * (((Tr i).count e + (Tr i).count (edgeSwap e) : ℕ) : ℝ) ≤ 1 / 1 := by
    intro e
    have h1 : (gEdges G).toList.count e + (gEdges G).toList.count (edgeSwap e) ≤ 1 := by
      have ha := List.nodup_iff_count_le_one.1 (Finset.nodup_toList (gEdges G)) e
      have hb := List.nodup_iff_count_le_one.1 (Finset.nodup_toList (gEdges G)) (edgeSwap e)
      by_cases he : e ∈ gEdges G
      · have : edgeSwap e ∉ (gEdges G).toList := fun h => by
          have h2 := (mem_gEdges.1 (Finset.mem_toList.1 h)).1
          have h3 := (mem_gEdges.1 he).1
          exact lt_asymm h2 h3
        rw [List.count_eq_zero_of_not_mem this]
        omega
      · have : e ∉ (gEdges G).toList := fun h => he (Finset.mem_toList.1 h)
        rw [List.count_eq_zero_of_not_mem this]
        omega
    simpa [hπ, hTr] using (by exact_mod_cast h1 :
      (((gEdges G).toList.count e + (gEdges G).toList.count (edgeSwap e) : ℕ) : ℝ) ≤ 1)
  have hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (2 * gsM q k g Δ) := by
    have h1 := le_pow_pfW hq k
    have h2 : q ^ pfW q k ≤ q ^ (2 * gsM q k g Δ) :=
      Nat.pow_le_pow_right (by omega) (by have := gsM_ge q k g Δ; omega)
    have h3 : 2 * ((r + 1) + (r' + 1)) ≤ 896 * k ^ 2 := by nlinarith
    exact h3.trans (h1.trans h2)
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  obtain ⟨hmu0, hmu⟩ := gs_mu (k := k) (g := g) hq hΔ
  have hdisc := gs_disc hmu hlam0 hlam9
  obtain ⟨hR0, hR⟩ := gs_disc_ratio hmu0 hmu hlam0 hlam9
  have hMr := gsM_pos q k g Δ
  have hcoef := gs_coef_le (g := g) hq hk hΔ hpk hR0 hR hmu
  have hw0 := fun i => pW_nonneg (G := G) (M := gsM q k g Δ) hπ0 (zero_le_one (α := ℝ)) i
  have hmult := pblk_mult_le (G := G) (VP := VP) (VP0 := VP0) hM1 hnM hπ0 hnd (le_refl (1 : ℝ)) hcount
  rw [div_one] at hmult
  have hω : (0 : ℝ) < 1 / (1 * (25 * ((gsM q k g Δ : ℕ) : ℝ) ^ 2)) := by positivity
  have key := qsec_decay_of_family_sweep hq hΔ hgap hconn hn2 hpk hB
    (pW (G := G) (M := gsM q k g Δ) π 1) (pA VP VP0 (M := gsM q k g Δ)) (pE VP VP0 (M := gsM q k g Δ))
    hw0 (connOn_pblk hM1 hnM)
    (fun i => nonempty_of_connOn (connOn_pblk hM1 hnM i)
      (Finset.card_pos.mp (by have := two_mul_le_card_pA (VP := VP) (VP0 := VP0) hM1 hnM i; omega)))
    (pE_subset hTG) (amin := 2 * gsM q k g Δ) (amax := 9 * gsM q k g Δ + 1) (two_mul_le_card_pA hM1 hnM)
    (card_pA_le hM1 hnM) hd (ell0 := 6) (by norm_num) hmult
    Sum.inr Sum.inr_injective hω (fun z => rfl) (fun z x hx => mem_pA_of_mem_edge z hx)
    (P := Fin 1) π hπ0 hπ1 (fun i => (VP i).v) (gsM_ge q k g Δ) hnM
    Sum.inl Sum.inl_injective (fun i s => rfl) (fun i s => pathSitesV_subset_pA hM1 hnM i s)
    hLM.le (by omega) hL hρ₀ htr hcap hmu0 (by linarith)
    (by
      have h := gs_small1 (g := g) hq hk hΔ hpk hR0 hR
      rwa [one_div_one_div, one_mul])
    (gs_small2 hq hΔ hcoef) hT1
  -- the quantities in the bound
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hWn : ∑ i, pW (G := G) (M := gsM q k g Δ) π 1 i ≤ (n : ℝ) ^ 2 :=
    (sum_pW_le hM1 hπ1 le_rfl).trans (by exact_mod_cast add_card_edgeFinset_le_sq G)
  have hW0 : 0 ≤ ∑ i, pW (G := G) (M := gsM q k g Δ) π 1 i := Finset.sum_nonneg fun i _ => hw0 i
  have hqf0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ (2 * gsM q k g Δ) := by positivity
  have hqf1 : 1 / (q : ℝ) ^ (2 * gsM q k g Δ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hq1
  have hc7 := lem7C_le_rsC7k hq hpk (gsM q k g Δ)
  have hc70 := lem7C_nonneg hq1' r r' (9 * gsM q k g Δ + 1)
  have hb : sdB q k r r' ≤ rsBk q k := seed_le_rsBk hq hpk
  have hb0 := sdB_nonneg hq k r r'
  have hkr : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
  have hx' : swX (r + 1) (r' + 1) α Bs ρ₀ 0 ≤ 2 * (n : ℝ) * (k : ℝ) * Real.log q := by
    have h1 : ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) ≤ (n : ℝ) * k := by
      exact_mod_cast Nat.mul_le_mul_left n hpk
    calc _ ≤ 2 * ((n * ((r + 1) + (r' + 1)) : ℕ) : ℝ) * Real.log q :=
          Drel_haarCE_le_index_n (r + 1) (r' + 1) α hq1' (posDef_winState _ _ α Bs hρ₀ 0)
            (by rw [trace_winState]; exact htr)
      _ ≤ 2 * ((n : ℝ) * k) * Real.log q := mul_le_mul_of_nonneg_right (by linarith) hlog
      _ = _ := by ring
  have hx0 : 0 ≤ swX (r + 1) (r' + 1) α Bs ρ₀ 0 :=
    (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (posDef_winState _ _ α Bs hρ₀ 0)
  have hy : ∑ i, pW (G := G) (M := gsM q k g Δ) π 1 i *
      Rqc.Drel ρ₀ (latIndepCE (r + 1) (r' + 1) α (pA VP VP0 (M := gsM q k g Δ) i) ρ₀) ≤
      (n : ℝ) ^ 2 * (2 * (k : ℝ) * ((9 * gsM q k g Δ + 1 : ℕ) : ℝ) * Real.log q) := by
    have hs0 : 0 ≤ 2 * (k : ℝ) * ((9 * gsM q k g Δ + 1 : ℕ) : ℝ) * Real.log q := by positivity
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i))
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hWn hs0))
    refine (Drel_latIndepCE_le_index hq1' _ hρ₀ htr).trans (mul_le_mul_of_nonneg_right ?_ hlog)
    have hcard : ((pA VP VP0 (M := gsM q k g Δ) i).card : ℝ) ≤ ((9 * gsM q k g Δ + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_pA_le hM1 hnM i
    exact mul_le_mul (by linarith) hcard (Nat.cast_nonneg _) (by positivity)
  have hC0 := (gsC0_pos q k g Δ).le
  -- the first term
  have hT1' := div_le_div_of_nonneg_right (gs_first_le hC0 (gsB_nonneg (k := k) (g := g) hq hΔ) hcoef hn1
    (Nat.cast_nonneg k) hlog (Nat.cast_nonneg (9 * gsM q k g Δ + 1)) hx0 hx' hc70 hc7 hqf0 hqf1 hW0 hWn hb0 hb
    hdisc hy) (show 0 ≤ (1 + 1 / gsMuInv q k g Δ) ^ T by positivity)
  have hZ := gs_term1 (k := k) (g := g) hn2 hq hk hΔ hθ hT
  -- the second term
  have hbL0 : 0 ≤ sdB q k r r' * ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ := by positivity
  have hbL : sdB q k r r' * ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ ≤
      rsBk q k * ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
  have hT2 := gs_second_le hC0 hc70 hc7 hqf0 hqf1 hW0 hWn hn1 hbL0 hbL
    (by linarith [forty_le_gsMuInv (k := k) (g := g) hq hΔ] : (1 : ℝ) ≤ gsMuInv q k g Δ)
  have hY := gs_term2 (g := g) hn2 hq hk hΔ hθ
  have e1 : ∀ a b D : ℝ, a * b / D = a * (b / D) := fun a b D => mul_div_assoc a b D
  rw [e1 (1 / (q : ℝ) ^ (2 * gsM q k g Δ)) ((∑ i, pW (G := G) (M := gsM q k g Δ) π 1 i) * sdB q k r r')] at key
  simp only [gsZ0, gsC0] at hZ hT1' hT2 hY
  linarith

/-! ## The seed -/

/-- After a seed of `(1,1)` error `q^{−2L}` and any later gates, the Bell weights of a mixture of a `Q`-supported
state and the maximally mixed state are capped on sets of at most `L` sites. -/
theorem bellK_cap_of_seed (hq : 2 ≤ q) (hn : 1 ≤ n) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    {b : ℕ} (W : Fin b → Edge n) (hW : MErrLe (q := q) W (1 / (q : ℝ) ^ (2 * L))) (l : List (Edge n))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (bellK α S * chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) (Rqc.mixId δ ρ₀)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hu : bellU q S = 1 / (q : ℝ) ^ (2 * S.card) := by
    unfold bellU
    rw [one_div, ← pow_mul, mul_comm]
  have huL : 1 / (q : ℝ) ^ (2 * L) ≤ bellU q S := by
    rw [hu]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hqR (by omega))
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  have e : List.ofFn W ++ l = List.ofFn (cat W l.get) := by rw [List.ofFn_fin_append, List.ofFn_get]
  have h1 := latPair_weight_le_of_Q hq hn S i j (cat W l.get) (mErrLe_cat_right W l.get hW).1 hρ₀ hQ
  rw [← e] at h1
  have h1' : 1 / ((q : ℝ) ^ S.card) ^ 2 = bellU q S := by rw [hu, ← pow_mul, mul_comm]
  rw [h1'] at h1
  set σ₁ := Rqc.mixId 1 ρ₀ with hσ₁def
  have hσ₁ : σ₁ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have hmix : Rqc.mixId δ ρ₀ = (1 - δ) • ρ₀ + δ • σ₁ := by
    rw [hσ₁def, Rqc.mixId, Rqc.mixId, sub_self, zero_smul, zero_add, smul_smul, mul_one_div]
  have h2 := re_trace_latPair_le_one hq1 (mem_stateSet_chanList (r + 1) (r' + 1) α (List.ofFn W ++ l) hσ₁) S i j
  have hu0 := win_bellU_pos hq1 S
  rw [hmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - δ)
  have h4 := mul_le_mul_of_nonneg_left h2 hδ0.le
  have h5 : (1 - δ) * (bellU q S + 1 / (q : ℝ) ^ (2 * L)) ≤ bellU q S + 1 / (q : ℝ) ^ (2 * L) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

/-- The windows of a gapless sequence as one gate list. -/
def winList (Bs : ℕ → List (Edge n)) : ℕ → List (Edge n)
  | 0 => []
  | t + 1 => winList Bs t ++ Bs t

theorem winState_eq_chanList {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (Bs : ℕ → List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (t : ℕ) :
    winState p p' α Bs ρ t = chanList p p' α (winList Bs t) ρ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [winList, chanList_append, ← ih]; rfl

/-- The state before gate `i` of the list `B` is the state after the first `i` gates. -/
theorem sweepState_gateSeq_take {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (B : List (Edge n))
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {i : ℕ} (hi : i ≤ B.length) :
    sweepState (gateSeq p p' α B) ρ i = chanList p p' α (B.take i) ρ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < B.length := hi
    rw [List.take_succ_eq_append_getElem h, chanList_append, ← ih h.le]
    show gateSeq p p' α B i _ = _
    rw [gateSeq_of_lt p p' α h]
    rfl

/-- **The `Q` sectors along consecutive sweeps.** On a connected graph with `gsL ≤ n`, after a seed with `(1,1)` error
at most `gsEtaQ` and `N ≥ gsNQ` consecutive graph sweeps, a `Q`-supported state is within `midTmin k θ` of its global
twirl. No expansion of the graph is used. -/
theorem qsecLe_sweep (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hθ : 0 < θ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {r r' : ℕ} (hrk : r + r' + 2 ≤ k)
    (hL : gsL n q k g Δ θ ≤ n) {b : ℕ} (W : Fin b → Edge n) (hW : MErrLe (q := q) W (gsEtaQ n q k g Δ θ))
    {Bs : ℕ → List (Edge n)} (hB : ∀ t, GraphSweep G g (Bs t)) {N : ℕ} (hN : gsNQ n q k g Δ θ ≤ N) (hN1 : 1 ≤ N) :
    QSecLe n q r r' (List.ofFn W ++ winList Bs N) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hn1 : 1 ≤ n := by have := amax_lt_gsL n q k g Δ θ; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hδ₀ : (0 : ℝ) < min 1 (1 / (q : ℝ) ^ (2 * gsL n q k g Δ θ)) := lt_min one_pos (by positivity)
  refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) (Rqc.mixId δ ρ₀) with hρdef
  have hpd : ρ.PosDef := posDef_chanList _ _ α _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 hδ1)
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact Rqc.re_trace_mixId hρ₀.2 δ
  have key := qsec_sweep_of_cap (g := g) hq hk hΔ hgap hθ hconn (by omega) hL hB hpd htr
    (fun t i hi S _ hS => by
      have h := bellK_cap_of_seed hq hn1 W hW (winList Bs t ++ (Bs t).take i) hρ₀ hQ hδ.1 hδ1
        (hδ.2.le.trans (min_le_right _ _)) S hS
      rw [chanList_append, chanList_append, ← hρdef, ← winState_eq_chanList, ← sweepState_gateSeq_take _ _ hi] at h
      exact h) hN hN1
  unfold swX at key
  rw [winState_eq_chanList, hρdef, ← chanList_append] at key
  exact key

end StrongKDesign

end
