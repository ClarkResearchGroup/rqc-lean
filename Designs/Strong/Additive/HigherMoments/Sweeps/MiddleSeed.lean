import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Sweeps.SeedFilter
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeedStatement
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic
import Designs.KCopies.Step7CloseRecursion.ConstantBounds
import Designs.KCopies.Step7CloseRecursion.Decay
import Designs.Strong.Additive.HigherMoments.Sweeps.Ordinary

/-!
# Consecutive sweeps after a seed of constant accuracy

A seed of `(1,1)` error `θ²/(64 k²)`, independent of the number of sites, followed by
`O(k log(2k) log(2nk/θ))` consecutive sweeps of a connected graph, gives every sector `p + p' ≤ k` within `θ`.

The seeded state of a mixed sector is embedded into the direct sum of its harmonic sectors and moved, once, to a
state whose blocks have small Bell weights (`exists_filtered`). The sweeps then bring each block within relative
entropy `θ²/16` of Haar, and the blocks are reassembled. The move costs a distance independent of the sweeps.

## Main results

* `drel_filtered_le`: entropy decay of one harmonic block with Bell weights at most `D₀ α^|A|`;
* `exists_filtered_state`: in one mixed sector, a state close to the seeded one that the sweeps bring close to Haar;
* `sum_abs_le_of_filtered`: the bound for one mixed sector;
* `exists_split_sweeps`: what the consecutive sweeps do, sector by sector, for counts of sweeps that satisfy `SweepCount`;
* `exists_sweepCount`: such counts, with a total of at most `sweepC q g / 40 · k log(2k) log(2nk/θ)`;
* `middleWinAt_of_blockDecay`: the middle conclusion from the decay of the harmonic blocks;
* **`middleSweepSeed`**: `MiddleSweepSeed` holds, with the constant `sweepC q g / 40`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q k g : ℕ}

theorem winList_add (Bs : ℕ → List (Edge n)) (a : ℕ) :
    ∀ b, winList Bs (a + b) = winList Bs a ++ winList (fun s => Bs (a + s)) b
  | 0 => by simp [winList]
  | b + 1 => by
    rw [← Nat.add_assoc, winList, winList_add Bs a b, winList, List.append_assoc]

/-- The pair marginals of a seeded block: the seed's `(1,1)` error, weighted by the trace of the block. -/
theorem margH_seed (hq : 2 ≤ q) (hn : 1 ≤ n) {a : ℕ} (W : Fin a → Edge n) {η : ℝ}
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 η) (p r : ℕ) (β : Type) [Fintype β] [DecidableEq β]
    (Y : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ) (hY : Y.PosSemidef)
    (hh : harmProj n q p r β * Y = Y) :
    MargH n q η p r β (chanList p r β (List.ofFn W) Y) := by
  match p, r, Y, hY, hh with
  | 0, _, _, _, _ => exact trivial
  | _ + 1, 0, _, _, _ => exact trivial
  | a' + 1, b' + 1, Y, hY, hh =>
    intro i j M hM hM1
    have ht0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hY.trace_nonneg).1
    rw [trace_chanList]
    rcases ht0.eq_or_lt with h0 | hpos
    · have him : Y.trace.im = 0 := ((Complex.le_def.mp hY.trace_nonneg).2).symm
      have hY0 : Y = 0 := hY.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      subst hY0
      simp
    · set t := Y.trace.re with ht
      set ρ := (t⁻¹ : ℝ) • Y with hρdef
      have hρ : ρ ∈ Rqc.stateSet (PReg n q (a' + 1) (b' + 1) × β) := by
        refine ⟨hY.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hρdef, trace_smul, Complex.smul_re, smul_eq_mul, ← ht, inv_mul_cancel₀ hpos.ne']
      have hYρ : Y = t • ρ := by rw [hρdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hρh : (1 - pairProj (n := n) (q := q) a' b' β) * ρ = ρ := by
        have h : (1 - pairProj (n := n) (q := q) a' b' β) * Y = Y := hh
        rw [hρdef, Matrix.mul_smul, h]
      have h := pairMarg_of_seed hq hn W hW hρ hρh i j M hM hM1
      conv_lhs => rw [hYρ]
      rw [LinearMap.map_smul_of_tower, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, mul_comm _ t]
      exact mul_le_mul_of_nonneg_left h hpos.le

theorem capH_inv_smul {p r : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {Y : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ} {B : Finset (Fin n) → ℝ} {v : ℝ} (hv : 0 < v)
    (h : CapH n q (fun A => B A * v) p r β Y) : CapH n q B p r β ((v⁻¹ : ℝ) • Y) := by
  match p, r, Y, h with
  | 0, _, _, _ => exact trivial
  | _ + 1, 0, _, _ => exact trivial
  | a + 1, b + 1, Y, h =>
    intro A i j
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ hv, mul_comm v]
    exact h A i j

/-- **Entropy decay of one harmonic block.** `T₁ + E` graph sweeps bring a harmonic state of the sector `(p, r)` whose
Bell weights are at most `D₀ α^|A|` within relative entropy `t` of Haar: `T₁` sweeps bring the weights on at most `L`
sites below the cap, and `E` sweeps do the rest. -/
theorem drel_filtered_le (hq : 2 ≤ q) (hk : 2 ≤ k) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {Bs : ℕ → List (Edge n)} (hB : ∀ s, GraphSweep G g (Bs s)) {t D₀ : ℝ} (ht : 0 ≤ t) (hD : 1 ≤ D₀)
    {L T₁ E : ℕ} (hT₁ : 3 * (k : ℝ) * (Real.log D₀ + 2 * L * Real.log q) ≤ T₁)
    (hQ : ∀ r r' : ℕ, r + r' + 2 ≤ k → ∀ Bs' : ℕ → List (Edge n), (∀ s, GraphSweep G g (Bs' s)) →
      ∀ (α : Type) [Fintype α] [DecidableEq α]
        (ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
        ρ₀.PosDef → ρ₀.trace.re = 1 →
        (∀ s, ∀ i ≤ (Bs' s).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
          (bellK α S * gst (r + 1) (r' + 1) α Bs' ρ₀ s i).trace.re ≤ 3 * bellU q S) →
        swX (r + 1) (r' + 1) α Bs' ρ₀ E ≤ t)
    (hord : ∀ p r : ℕ, (p = 0 ∨ r = 0) → 1 ≤ p + r → p + r ≤ k → SecLe n q p r (winList Bs (T₁ + E)) t)
    {p r : ℕ} (hpr : p + r ≤ k) (β : Type) [Fintype β] [DecidableEq β]
    (σ : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ) (hσ : σ ∈ Rqc.stateSet (PReg n q p r × β))
    (hh : harmProj n q p r β * σ = σ)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) p r β σ) :
    Rqc.Drel (chanList p r β (winList Bs (T₁ + E)) σ)
      (haarCE p r β (chanList p r β (winList Bs (T₁ + E)) σ)) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  have one_sided : (p = 0 ∨ r = 0) → Rqc.Drel (chanList p r β (winList Bs (T₁ + E)) σ)
      (haarCE p r β (chanList p r β (winList Bs (T₁ + E)) σ)) ≤ t := by
    intro h0
    have hs : SecLe n q p r (winList Bs (T₁ + E)) t := by
      rcases Nat.eq_zero_or_pos (p + r) with h | h
      · obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
        exact secLe_zero_zero hq1 _ ht
      · exact hord p r h0 h hpr
    have := harmLe_of_secLe ht hs β σ hσ hh
    rwa [mixChan_unit] at this
  match p, r, σ, hσ, hh, hcap, hpr, one_sided with
  | 0, _, _, _, _, _, _, one_sided => exact one_sided (Or.inl rfl)
  | _ + 1, 0, _, _, _, _, _, one_sided => exact one_sided (Or.inr rfl)
  | a + 1, b + 1, σ, hσ, hh, hcap, hpr, _ =>
    have hhσ : (1 - pairProj (n := n) (q := q) a b β) * σ = σ := hh
    have hne : Nonempty (PReg n q a b × β) := by
      rcases isEmpty_or_nonempty (PReg n q (a + 1) (b + 1) × β) with h | h
      · have := hσ.2
        simp [Matrix.trace] at this
      · obtain ⟨w⟩ := h
        exact ⟨(pairSplit β 0 0 w).2⟩
    have hB' : ∀ s u v, G.Adj u v → ∃ e ∈ Bs s, edgeSym e = s(u, v) := fun s u v huv => (hB s).1.2 u v huv
    refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ β hσ).tendsto.comp (Rqc.tendsto_mixId hσ)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with δ hδ
    have hδ0 : 0 ≤ δ := hδ.1.le
    have hδ1 : δ ≤ 1 := hδ.2.le
    set ρ₀ := chanList (a + 1) (b + 1) β (winList Bs T₁) (Rqc.mixId δ σ) with hρ₀
    have hpd : ρ₀.PosDef := posDef_chanList _ _ β _ (Rqc.posDef_mixId hσ.1 hσ.2 hδ.1 hδ1)
    have htr : ρ₀.trace.re = 1 := by rw [hρ₀, trace_chanList]; exact Rqc.re_trace_mixId hσ.2 δ
    have key := hQ a b (by omega) (fun s => Bs (T₁ + s)) (fun s => hB _) β ρ₀ hpd htr (fun s i hi S _ hS => by
      have h : (bellK β S * chanList (a + 1) (b + 1) β
          (winList (fun s => Bs (T₁ + s)) s ++ (Bs (T₁ + s)).take i) ρ₀).trace.re ≤ 3 * bellU q S := by
        refine re_trace_bellK_le_of_latPair fun i' j => ?_
        set l := winList (fun s => Bs (T₁ + s)) s ++ (Bs (T₁ + s)).take i with hl
        have h1 := cap_of_bell_bounds hq hk hG hB' hσ hhσ hD hcap hT₁ l S hS i' j
        rw [chanList_append] at h1
        rw [hρ₀]
        set τ := chanList (a + 1) (b + 1) β l (chanList (a + 1) (b + 1) β (winList Bs T₁) σ) with hτ
        have hu : (0 : ℝ) ≤ bellU q S := by unfold bellU; positivity
        have e : (δ / (Fintype.card (PReg n q (a + 1) (b + 1) × β) : ℝ)) * (latPair (q := q) β S i' j).trace.re =
            δ * bellU q S := by
          rw [← re_trace_latPair_div (α := β) hq1 S i' j]; ring
        have hmix : (latPair β S i' j * chanList (a + 1) (b + 1) β l
              (chanList (a + 1) (b + 1) β (winList Bs T₁) (Rqc.mixId δ σ))).trace.re =
            (1 - δ) * (latPair β S i' j * τ).trace.re + δ * bellU q S := by
          rw [← chanList_append, Rqc.mixId, map_add, LinearMap.map_smul_of_tower,
            LinearMap.map_smul_of_tower, chanList_one, chanList_append, ← hτ, Matrix.mul_add, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re,
            Complex.smul_re, smul_eq_mul, smul_eq_mul, e]
        rw [hmix]
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - δ by linarith)
        have h3 : (1 - δ) * (2 * bellU q S) ≤ 2 * bellU q S :=
          mul_le_of_le_one_left (by linarith) (by linarith)
        have h4 : δ * bellU q S ≤ bellU q S := mul_le_of_le_one_left hu hδ1
        linarith
      rw [chanList_append, ← winState_eq_chanList, ← sweepState_gateSeq_take _ _ hi] at h
      exact h)
    unfold swX at key
    rw [winState_eq_chanList, hρ₀, ← chanList_append, ← winList_add] at key
    exact key

/-! ## Blocks of the direct sum -/

section Sum

variable {p r : ℕ} (D : Levels p r)

theorem blk_repChan (x : D.L) (l : List (Edge n)) (X : Matrix (D.Idx n q) (D.Idx n q) ℂ) :
    blk D x (repChan (D.rep n q) l X) = chanList (D.P x) (D.R x) (D.Mu x) l (blk D x X) := by
  set K : D.L → Type := fun y => PReg n q (D.P y) (D.R y) × D.Mu y with hK
  have hsub : ∀ Y : Matrix (D.Idx n q) (D.Idx n q) ℂ,
      (blockIncl K x)ᴴ * Y * ((blockIncl K x)ᴴ)ᴴ = blk D x Y := fun Y => by
    rw [conjTranspose_conjTranspose]
    refine (mul_blockIncl ((blockIncl K x)ᴴ * Y) x).trans ?_
    ext a b
    show ((blockIncl K x)ᴴ * Y) a ⟨x, b⟩ = Y ⟨x, a⟩ ⟨x, b⟩
    have hb : ∀ j, (blockIncl K x)ᴴ a j = if j = ⟨x, a⟩ then 1 else 0 := fun j => by
      show star ((1 : Matrix (D.Idx n q) (D.Idx n q) ℂ) j ⟨x, a⟩) = _
      rw [one_apply]
      split_ifs <;> simp
    rw [mul_apply]
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hint : ∀ U : UG (Reg n q), (parRepA (D.P x) (D.R x) (D.Mu x) U : Matrix (K x) (K x) ℂ) * (blockIncl K x)ᴴ =
      (blockIncl K x)ᴴ * (D.rep n q U : Matrix (D.Idx n q) (D.Idx n q) ℂ) := fun U => by
    have h := congrArg conjTranspose (blockDiagonal'_mul_blockIncl (K := K)
      (fun y => (parRepA (D.P y) (D.R y) (D.Mu y) U : Matrix (K y) (K y) ℂ)ᴴ) x)
    rw [conjTranspose_mul, conjTranspose_mul, blockDiagonal'_conjTranspose, conjTranspose_conjTranspose] at h
    simp only [conjTranspose_conjTranspose] at h
    rw [Levels.coe_rep]
    exact h.symm
  have h := conj_repChan (π := D.rep n q) (π' := parRepA (D.P x) (D.R x) (D.Mu x)) (A := (blockIncl K x)ᴴ)
    hint l X
  rw [hsub, hsub] at h
  rw [chanList_eq_repChan]
  exact h

/-- The global twirl absorbs the gate twirls. -/
theorem repHaar_repChan {m : Type*} [Fintype m] [DecidableEq m] (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ)
    (l : List (Edge n)) (X : Matrix m m ℂ) : repHaar π (repChan π l X) = repHaar π X := by
  have hE : Rqc.IsCondExp (repHaar π) := Rqc.isCondExp_groupTwirl _ _
  have hgate : ∀ (e : Edge n) (Y : Matrix m m ℂ),
      repHaar π (Rqc.groupTwirl (haar (Fin q × Fin q)) (π.comp (gateRep e)) Y) = repHaar π Y := fun e Y => by
    have hF : Rqc.IsCondExp (Rqc.groupTwirl (haar (Fin q × Fin q)) (π.comp (gateRep e))) :=
      Rqc.isCondExp_groupTwirl _ _
    rw [Matrix.ext_iff_trace_mul_right]
    intro Z
    have hfix : Rqc.groupTwirl (haar (Fin q × Fin q)) (π.comp (gateRep e)) (repHaar π Z) = repHaar π Z := by
      refine Rqc.groupTwirl_of_inRepCommutant _ (fun u => ?_)
      exact Rqc.inRepCommutant_groupTwirl _ _ _ (gateRep e u)
    rw [hE.trace_mul, hF.trace_mul, hfix, ← hE.trace_mul]
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    change repHaar π (repChan π l (Rqc.groupTwirl _ (π.comp (gateRep e)) X)) = _
    rw [ih, hgate]

theorem repMix_unit {m : Type*} [Fintype m] [DecidableEq m] (π : UG (Reg n q) →ₜ* unitaryGroup m ℂ)
    (l : List (Edge n)) (X : Matrix m m ℂ) :
    repMix π (fun _ : Unit => 1) (fun _ => l) X = repChan π l X := by
  simp [repMix_apply]

end Sum

/-- **The filtered state of one mixed sector.** A seed with `(1,1)` error `z`, then `B₁`, which brings every harmonic block with
Bell weights `max 4 z⁻¹ · α^|A|` within relative entropy `t`, then `B₂`, which contracts by `c`. In the direct sum of the
harmonic sectors, the seeded state is close to a state `X'` that `B₁` and `B₂` bring close to its Haar average, with an
error that does not depend on the seed. -/
theorem exists_filtered_state (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k) {a : ℕ}
    (W : Fin a → Edge n) {z : ℝ} (hz : 0 < z) (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1)
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 z) (B₁ B₂ : List (Edge n)) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β σ →
      Rqc.Drel (chanList P R β B₁ σ) (haarCE P R β (chanList P R β B₁ σ)) ≤ t)
    (hc : HsContr n q p r (fun _ : Unit => 1) (fun _ => B₂) c)
    {α : Type} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) :
    ∃ (D : SectorDecomp n q p r α) (X' : Matrix (D.Idx n q) (D.Idx n q) ℂ), X'.PosSemidef ∧ X'.trace.re = 1 ∧
      EffClose (D.lift * chanList p r α (List.ofFn W) ρ * D.liftᴴ) X' (Real.sqrt (4 * ((p : ℝ) * r) * z)) ∧
      OvlClose (D.lift * chanList p r α (List.ofFn W) ρ * D.liftᴴ) X' (4 * ((p : ℝ) * r) * z) ∧
      ∀ (Ω : Type) [Fintype Ω] (M' : Ω → Matrix (D.Idx n q) (D.Idx n q) ℂ), (∀ o, (M' o).PosSemidef) → ∑ o, M' o = 1 →
        ∑ o, |(M' o * repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')).trace.re -
          (M' o * repHaar (D.rep n q) X').trace.re| ≤ 2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := exists_sectorDecomp (n := n) (q := q) p r α
  set ρW := chanList p r α (List.ofFn W) ρ with hρW
  have hρWs : ρW ∈ Rqc.stateSet (PReg n q p r × α) := mem_stateSet_chanList _ _ α _ hρ
  set X := D.lift * ρW * D.liftᴴ with hX
  have hXpsd : X.PosSemidef := hρWs.1.mul_mul_conjTranspose_same _
  have hXtr : X.trace.re = 1 := by rw [hX, D.trace_lift_conj]; exact hρWs.2
  have hXH : D.harmSum n q * X = X := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.harmSum_mul_lift]
  have hmarg : ∀ x, MargH n q z (D.P x) (D.R x) (D.Mu x) (blk D.toLevels x X) := fun x => by
    have h1 : blk D.toLevels x X = D.J x * ρW * (D.J x)ᴴ := by
      ext a b
      simp only [submatrix_apply, hX, mul_apply, conjTranspose_apply, SectorDecomp.lift, of_apply]
    have h2 : D.J x * ρW * (D.J x)ᴴ =
        chanList (D.P x) (D.R x) (D.Mu x) (List.ofFn W) (D.J x * ρ * (D.J x)ᴴ) := by
      rw [hρW, chanList_eq_repChan, chanList_eq_repChan]
      exact conj_repChan (D.intertwine x) (List.ofFn W) ρ
    rw [h1, h2]
    refine margH_seed hq hn W hW _ _ _ _ (hρ.1.mul_mul_conjTranspose_same _) ?_
    simp only [← Matrix.mul_assoc, D.harm]
  obtain ⟨X', hX'psd, hX'tr, hX'H, hclose, hovl, hcap⟩ := exists_filtered_ovl D.toLevels (d := k) hq hn (by omega)
    (by omega) (by omega) hz hz1 hXpsd hXtr hXH hmarg
  set Φ₁ := repChan (D.rep n q) B₁ X' with hΦ₁
  have hΦpsd : Φ₁.PosSemidef := posSemidef_repChan _ hX'psd
  have hΦtr : Φ₁.trace.re = 1 := by rw [hΦ₁, trace_repChan]; exact hX'tr
  -- the blocks
  have hblock : ∀ x, Rqc.Drel (blk D.toLevels x Φ₁)
      (haarCE (D.P x) (D.R x) (D.Mu x) (blk D.toLevels x Φ₁)) ≤ (blk D.toLevels x X').trace.re * t := by
    intro x
    rw [hΦ₁, blk_repChan]
    set Y := blk D.toLevels x X' with hY
    have hYpsd : Y.PosSemidef := hX'psd.submatrix _
    have hv0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hYpsd.trace_nonneg).1
    rcases hv0.eq_or_lt with h0 | hpos
    · have him : Y.trace.im = 0 := ((Complex.le_def.mp hYpsd.trace_nonneg).2).symm
      have hY0 : Y = 0 := hYpsd.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      rw [← h0, zero_mul, hY0]
      simp [Rqc.Drel]
    · set v := Y.trace.re with hv
      set σ := (v⁻¹ : ℝ) • Y with hσdef
      have hσ : σ ∈ Rqc.stateSet (PReg n q (D.P x) (D.R x) × D.Mu x) := by
        refine ⟨hYpsd.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hσdef, trace_smul, Complex.smul_re, smul_eq_mul, ← hv, inv_mul_cancel₀ hpos.ne']
      have hharm : harmProj n q (D.P x) (D.R x) (D.Mu x) * σ = σ := by
        have h := congrArg (blk D.toLevels x) hX'H
        rw [Levels.harmSum, blk_blockDiagonal'_mul, ← hY] at h
        rw [hσdef, Matrix.mul_smul, h]
      have hPR : D.P x + D.R x ≤ k := by
        have h1 := D.hP x
        have h2 := D.hR x
        omega
      have hcapσ := capH_inv_smul (q := q) hpos (hcap x)
      have h := hdecay (D.P x) (D.R x) hPR (D.Mu x) σ hσ hharm hcapσ
      set ξ := chanList (D.P x) (D.R x) (D.Mu x) B₁ σ with hξ
      have hξpsd : ξ.PosSemidef := posSemidef_chanList _ _ _ _ hσ.1
      have e : chanList (D.P x) (D.R x) (D.Mu x) B₁ Y = v • ξ := by
        have e1 : Y = v • σ := by rw [hσdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hξ, e1, LinearMap.map_smul_of_tower]
      rw [e, (isCondExp_haarCE (D.P x) (D.R x) (D.Mu x)).Drel_smul hξpsd.isHermitian hpos]
      exact mul_le_mul_of_nonneg_left h hpos.le
  have hhell : ((Rqc.msqrt (Rqc.blockPinch Sigma.fst Φ₁) -
      Rqc.msqrt (repHaar (D.rep n q) (Rqc.blockPinch Sigma.fst Φ₁))) ^ 2).trace.re ≤ Real.sqrt t ^ 2 := by
    rw [Real.sq_sqrt ht]
    refine (D.hell_le_sum_Drel hΦpsd).trans ((Finset.sum_le_sum fun x _ => hblock x).trans_eq ?_)
    rw [← Finset.sum_mul, ← trace_eq_sum_blk, hX'tr, one_mul]
  have hΦH : D.harmSum n q * Φ₁ = Φ₁ := by
    have hX'R : X' * D.harmSum n q = X' := by
      have h := congrArg conjTranspose hX'H
      rwa [conjTranspose_mul, D.conjTranspose_harmSum, hX'psd.isHermitian.eq] at h
    have h : Φ₁ * D.harmSum n q = Φ₁ := by
      rw [hΦ₁, ← repChan_mul_fixed _ D.inRepCommutant_harmSum, hX'R]
    have h' := congrArg conjTranspose h
    rwa [conjTranspose_mul, D.conjTranspose_harmSum, hΦpsd.isHermitian.eq] at h'
  refine ⟨D, X', hX'psd, hX'tr, hclose, hovl, fun Ω _ M' hM' hsum' => ?_⟩
  have h := D.reassembly (w := fun _ : Unit => 1) (ls := fun _ => B₂) isMixWeight_unit hc0 hc hΦpsd hΦtr.le hΦH
    (Real.sqrt_nonneg t) hhell M' hM' hsum'
  simp only [repMix_unit] at h
  rwa [show repHaar (D.rep n q) Φ₁ = repHaar (D.rep n q) X' from repHaar_repChan _ _ _] at h

/-- **One mixed sector.** A seed with `(1,1)` error `z`, then `B₁`, which brings every harmonic block with Bell weights
`max 4 z⁻¹ · α^|A|` within relative entropy `t`, then `B₂`, which contracts by `c`. -/
theorem sum_abs_le_of_filtered (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) {p r : ℕ} (hpr : p + r ≤ k) {a : ℕ}
    (W : Fin a → Edge n) {z : ℝ} (hz : 0 < z) (hz1 : 8 * ((p : ℝ) * r) * z ≤ 1)
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 z) (B₁ B₂ : List (Edge n)) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hdecay : ∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
      (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
      harmProj n q P R β * σ = σ → CapH n q (fun A => max 4 z⁻¹ * colourAlpha q k ^ A.card) P R β σ →
      Rqc.Drel (chanList P R β B₁ σ) (haarCE P R β (chanList P R β B₁ σ)) ≤ t)
    (hc : HsContr n q p r (fun _ : Unit => 1) (fun _ => B₂) c)
    {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω] {ρ : Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p r × α)) (M : Ω → Matrix (PReg n q p r × α) (PReg n q p r × α) ℂ)
    (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * chanList p r α B₂ (chanList p r α B₁ (chanList p r α (List.ofFn W) ρ))).trace.re -
        (M o * haarCE p r α ρ).trace.re| ≤
      4 * Real.sqrt (4 * ((p : ℝ) * r) * z) + 2 * Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) := by
  classical
  obtain ⟨D, X', -, hX'tr, hclose, -, hfilt⟩ := exists_filtered_state hq hk hn hpr W hz hz1 hW B₁ B₂ ht hc0 hdecay hc hρ
  set β₀ := Real.sqrt (4 * ((p : ℝ) * r) * z) with hβ₀
  set ρW := chanList p r α (List.ofFn W) ρ with hρW
  have hρWs : ρW ∈ Rqc.stateSet (PReg n q p r × α) := mem_stateSet_chanList _ _ α _ hρ
  set X := D.lift * ρW * D.liftᴴ with hX
  have hXtr : X.trace.re = 1 := by rw [hX, D.trace_lift_conj]; exact hρWs.2
  have hE : Rqc.IsCondExp (repHaar (D.rep n q)) := Rqc.isCondExp_groupTwirl _ _
  refine D.sum_povm_le_of_lift (by positivity) (fun M' hM' hsum' => ?_) M hM hsum
  have e1 : D.lift * chanList p r α B₂ (chanList p r α B₁ ρW) * D.liftᴴ =
      repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X) := by
    rw [chanList_eq_repChan, chanList_eq_repChan, conj_repChan D.rep_mul_lift, conj_repChan D.rep_mul_lift, ← hX]
  have e2 : D.lift * haarCE p r α ρ * D.liftᴴ = repHaar (D.rep n q) X := by
    rw [← haarCE_chanList p r α (List.ofFn W) ρ, ← hρW, D.lift_haarCE, ← hX]
  rw [e1, e2]
  have htrX : X.trace.re = X'.trace.re := by rw [hXtr, hX'tr]
  have h1 : ∑ o, |(M' o * repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X)).trace.re -
      (M' o * repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')).trace.re| ≤ 2 * β₀ := by
    refine sum_abs_povm_le_of_effClose ?_ (by simp only [trace_repChan]; exact htrX)
      M' hM' hsum'
    exact effClose_map (fun Y hY => posSemidef_repChan _ hY) (fun Y => trace_repChan _ Y)
      (effClose_map (fun Y hY => posSemidef_repChan _ hY) (fun Y => trace_repChan _ Y) hclose)
  have h2 := hfilt Ω M' hM' hsum'
  have h3 : ∑ o, |(M' o * repHaar (D.rep n q) X').trace.re - (M' o * repHaar (D.rep n q) X).trace.re| ≤
      2 * β₀ := by
    have h := sum_abs_povm_le_of_effClose (effClose_map (fun Y hY => hE.posSemidef Y hY) (fun Y => hE.trace Y) hclose)
      (by rw [hE.trace, hE.trace]; exact htrX) M' hM' hsum'
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => abs_sub_comm _ _)) h
  have tri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
    have h1 := abs_sub_le a b d
    have h2 := abs_sub_le b c d
    linarith
  refine (Finset.sum_le_sum fun o _ => tri _ ((M' o * repChan (D.rep n q) B₂ (repChan (D.rep n q) B₁ X')).trace.re)
    ((M' o * repHaar (D.rep n q) X').trace.re) _).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-! ## The consecutive sweeps -/

/-- Conditions on the numbers of sweeps. `E` sweeps bring every mixed sector within relative entropy `t` of Haar if the Bell
weights on at most `L` sites are small (`mixed`), `T₁` sweeps make them small if they start at most `D₀ α^|A|` (`weights`), and
`No` sweeps bring the sectors with only `U` or only `Ū` within `t` (`ordinary`). -/
structure SweepCount (q k g : ℕ) (t D₀ : ℝ) (G : SimpleGraph (Fin n)) (L No T₁ E : ℕ) : Prop where
  one_le : 1 ≤ E
  ord_le : No ≤ T₁ + E
  weights : 3 * (k : ℝ) * (Real.log D₀ + 2 * L * Real.log q) ≤ T₁
  mixed : ∀ r r' : ℕ, r + r' + 2 ≤ k → ∀ Bs' : ℕ → List (Edge n), (∀ s, GraphSweep G g (Bs' s)) →
    ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
      ρ₀.PosDef → ρ₀.trace.re = 1 →
      (∀ s, ∀ i ≤ (Bs' s).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
        (bellK α S * gst (r + 1) (r' + 1) α Bs' ρ₀ s i).trace.re ≤ 3 * bellU q S) →
      swX (r + 1) (r' + 1) α Bs' ρ₀ E ≤ t
  ordinary : ∀ N, No ≤ N → ∀ p r : ℕ, (p = 0 ∨ r = 0) → 1 ≤ p + r → p + r ≤ k →
    ∀ (l B : List (Edge n)), Tiled N (GraphSweep G g) B → SecLe n q p r (l ++ B) t

/-- **What the sweeps do.** `T₁ + E + mwN2` consecutive sweeps split into `B₁` and `B₂`. The list `B₁` brings the sectors with
only `U` or only `Ū`, and every harmonic state with Bell weights at most `D₀ α^|A|`, within relative entropy `t` of Haar. The
list `B₂`, with any gates `y` after it, contracts in Hilbert–Schmidt norm. -/
theorem exists_split_sweeps (hq : 2 ≤ q) (hg : 1 ≤ g) {γ θ : ℝ} (hγ : 0 < γ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hgap : PathGapGe q k γ) {t D₀ : ℝ} (ht : 0 ≤ t) (hD : 1 ≤ D₀)
    {L No T₁ E : ℕ} (hS : SweepCount q k g t D₀ G L No T₁ E) {B : List (Edge n)}
    (hB : Tiled (T₁ + E + mwN2 k g γ θ) (GraphSweep G g) B) :
    ∃ B₁ B₂ : List (Edge n), B = B₁ ++ B₂ ∧
      (∀ (l : List (Edge n)) (p r : ℕ), (p = 0 ∨ r = 0) → 1 ≤ p + r → p + r ≤ k → SecLe n q p r (l ++ B₁) t) ∧
      (∀ (P R : ℕ), P + R ≤ k → ∀ (β : Type) [Fintype β] [DecidableEq β]
        (σ : Matrix (PReg n q P R × β) (PReg n q P R × β) ℂ), σ ∈ Rqc.stateSet (PReg n q P R × β) →
        harmProj n q P R β * σ = σ → CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) P R β σ →
        Rqc.Drel (chanList P R β B₁ σ) (haarCE P R β (chanList P R β B₁ σ)) ≤ t) ∧
      ∀ (y : List (Edge n)) (p r : ℕ), 1 ≤ p + r → p + r ≤ k →
        HsContr n q p r (fun _ : Unit => 1) (fun _ => B₂ ++ y) (sweepRate g γ ^ mwN2 k g γ θ) := by
  have hE1 := hS.one_le
  obtain ⟨B₁, B₂, rfl, hB₁, hB₂⟩ := tiled_split hB
  have hB₁' := hB₁
  obtain ⟨Bw, hBw, hBwl⟩ := hB₁'
  let Bs : ℕ → List (Edge n) := fun s => Bw ⟨min s (T₁ + E - 1), by omega⟩
  have hBs : ∀ s, GraphSweep G g (Bs s) := fun s => hBw _
  have hwin : winList Bs (T₁ + E) = B₁ := by
    rw [winList_eq, hBwl]
    congr 2
    funext i
    simp only [Bs]
    congr 1
    exact Fin.ext (by have := i.2; simp only; omega)
  have hsecB : ∀ (l : List (Edge n)) (p r : ℕ), (p = 0 ∨ r = 0) → 1 ≤ p + r → p + r ≤ k →
      SecLe n q p r (l ++ B₁) t := fun l p r h0 h1 h2 => hS.ordinary (T₁ + E) hS.ord_le p r h0 h1 h2 l B₁ hB₁
  refine ⟨B₁, B₂, rfl, hsecB, ?_, ?_⟩
  · intro P R hPR β _ _ σ hσ hharm hcap
    rw [← hwin]
    refine drel_filtered_le hq hk hconn hBs ht hD (L := L)
      hS.weights hS.mixed (fun p r h0 h1 h2 => ?_) hPR β σ hσ hharm hcap
    rw [hwin]
    exact hsecB [] p r h0 h1 h2
  · intro y p r h1 h2
    exact hsContr_sweeps (q := q) (k := k) hγ hgap h1 h2 hg hn
      (hasWindowsL_append (hasWindowsL_mono (hasWindowsL_of_tiled hB₂) fun T hT => hT.1.1) y)

/-- `mwN2` sweeps contract the squared Hilbert–Schmidt norm enough for the error `θ`. -/
theorem sqrt_sweepRate_pow_le (hg : 1 ≤ g) {γ θ : ℝ} (hγ : 0 < γ) (hk : 2 ≤ k) (hθ : 0 < θ) {p r : ℕ} (hpr : p + r ≤ k) :
    Real.sqrt (sweepRate g γ ^ mwN2 k g γ θ * (min p r : ℕ)) ≤ θ := by
  have hc0 : 0 ≤ sweepRate g γ ^ mwN2 k g γ θ := pow_nonneg (sweepRate_nonneg g γ) _
  have hsqc : Real.sqrt (sweepRate g γ ^ mwN2 k g γ θ * k) ≤ θ := by
    refine (Real.sqrt_le_sqrt (sweepRate_pow_mul_le hg hγ (by omega) hθ le_rfl)).trans_eq ?_
    exact Real.sqrt_sq hθ.le
  refine le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hc0)) hsqc
  exact_mod_cast (by omega : min p r ≤ k)

/-- The sectors with only `U` or only `Ū`, for gates `l`, then `B₁`, then `B₂`. -/
theorem parErrLe_ordinary_split (hq : 1 ≤ q) {l B₁ B₂ : List (Edge n)} {t c θ : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hθ : 0 ≤ θ)
    {p r : ℕ} (h0 : p = 0 ∨ r = 0) (hsec : 1 ≤ p + r → SecLe n q p r (l ++ B₁) t)
    (hcontr : 1 ≤ p + r → HsContr n q p r (fun _ : Unit => 1) (fun _ => B₂) c)
    (hle : Real.sqrt t + Real.sqrt (c * (min p r : ℕ)) / 2 ≤ θ) :
    ParErrLe (lawAvg (q := q) (l ++ (B₁ ++ B₂)).get) p r θ := by
  rcases Nat.eq_zero_or_pos (p + r) with h | hr
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
    exact parErrLe_lawAvg_of_Drel _ 0 0 hθ (secLe_two_sq_iff.mp (secLe_zero_zero hq _ (by positivity)))
  · have h := parErrLe_cat_of_harm (q := q) (p := p) (r := r) (t := t) (c := c) (θ := θ) hq
      (l ++ B₁).get B₂.get ht hc0
      (fun j a' b' ha hb => by
        rw [List.ofFn_get]
        obtain rfl : j = 0 := by omega
        obtain rfl : a' = p := by omega
        obtain rfl : b' = r := by omega
        exact harmLe_of_secLe ht (hsec hr))
      (by rw [List.ofFn_get]; exact hcontr hr) hle
    have e : lawAvg (q := q) (cat (l ++ B₁).get B₂.get) = lawAvg (l ++ (B₁ ++ B₂)).get := by
      refine lawAvg_eq_of_ofFn_eq ?_
      rw [show List.ofFn (cat (l ++ B₁).get B₂.get) =
        List.ofFn (l ++ B₁).get ++ List.ofFn B₂.get from List.ofFn_fin_append _ _]
      simp only [List.ofFn_get, List.append_assoc]
    rwa [e] at h

/-- Gates after a seed do not increase its `(1,1)` error. -/
theorem exists_seed_append {a : ℕ} (W : Fin a → Edge n) {z : ℝ} (hW : MErrLe (q := q) W z) (x : List (Edge n)) :
    ∃ (b : ℕ) (W' : Fin b → Edge n), ParErrLe (lawAvg (q := q) W') 1 1 z ∧ List.ofFn W' = List.ofFn W ++ x := by
  refine ⟨_, cat W x.get, (mErrLe_cat_right W x.get hW).1, ?_⟩
  rw [show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get, List.ofFn_get]

theorem four_mul_le_sq_of_add_le {p r : ℕ} (hpr : p + r ≤ k) : 4 * ((p : ℝ) * r) ≤ (k : ℝ) ^ 2 := by
  have h1 : (p : ℝ) + r ≤ k := by exact_mod_cast hpr
  have h2 : (0 : ℝ) ≤ (p : ℝ) + r := by positivity
  have h3 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg ((p : ℝ) - r)]

/-- **The middle conclusion from the block decay**: `T₁` sweeps lower the Bell weights, `E` sweeps bring every block
within relative entropy `θ²/16`, and `mwN2` sweeps contract. The seed error is `θ² / (64 k²)`. -/
theorem middleWinAt_of_blockDecay (hq : 2 ≤ q) (hg : 1 ≤ g) {γ θ : ℝ} (hγ : 0 < γ) (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hgap : PathGapGe q k γ)
    {t z : ℝ} (ht : t = θ ^ 2 / 16) (hz : z = 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2)
    {L No T₁ E : ℕ} (hS : SweepCount q k g t (max 4 z⁻¹) G L No T₁ E) :
    MiddleWinAt n q k (Tiled (T₁ + E + mwN2 k g γ θ) (GraphSweep G g)) θ 1 z := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht0 : 0 < t := by rw [ht]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  refine middleWinAt_of_forward
    (fun B hB => tiled_reverse (Pw := GraphSweep G g) (fun _ h => graphSweep_reverse h) hB) ?_
  intro a W hW x B y hB
  obtain ⟨B₁, B₂, rfl, hsecB, hdecay, hcontr⟩ := exists_split_sweeps hq hg hγ hk hn hconn hgap ht0.le
    (le_trans (by norm_num) (le_max_left _ _)) hS hB
  obtain ⟨b, W', hW', hlW'⟩ := exists_seed_append W hW x
  have hc0 : 0 ≤ sweepRate g γ ^ mwN2 k g γ θ := pow_nonneg (sweepRate_nonneg g γ) _
  have hsqt : Real.sqrt t = θ / 4 := by
    rw [ht, show θ ^ 2 / 16 = (θ / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- the sectors of `W x B₁ B₂ y`
  have hmain : AFwdLe (lawAvg (q := q) (List.ofFn W' ++ (B₁ ++ (B₂ ++ y))).get) k θ := by
    intro p r hpr
    have hsqc := sqrt_sweepRate_pow_le hg hγ hk hθ hpr
    by_cases h0 : p = 0 ∨ r = 0
    · exact parErrLe_ordinary_split hq1 ht0.le hc0 hθ.le h0 (fun h => hsecB _ p r h0 h hpr)
        (fun h => hcontr y p r h hpr) (by rw [hsqt]; linarith)
    · have hr : 1 ≤ p + r := by omega
      have hk0 : (0 : ℝ) < k := by linarith
      have h4prz : 4 * ((p : ℝ) * r) * z ≤ (θ / 8) ^ 2 := by
        refine (mul_le_mul_of_nonneg_right (four_mul_le_sq_of_add_le hpr) hz0.le).trans_eq ?_
        rw [hz]; field_simp; ring
      have hz1 : 8 * ((p : ℝ) * r) * z ≤ 1 := by
        have : (θ / 8) ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        linarith
      have hβ : Real.sqrt (4 * ((p : ℝ) * r) * z) ≤ θ / 8 :=
        (Real.sqrt_le_sqrt h4prz).trans_eq (Real.sqrt_sq (by positivity))
      intro α Ω _ _ _ test
      have hρ : test.ρ ∈ Rqc.stateSet (PReg n q p r × α) := ⟨test.ρ_psd, by rw [test.ρ_trace, Complex.one_re]⟩
      have h := sum_abs_le_of_filtered hq hk (by omega) hpr W' hz0 hz1 hW' B₁ (B₂ ++ y) ht0.le hc0 hdecay
        (hcontr y p r hr hpr) hρ test.M test.M_psd test.M_sum
      have e1 : ∀ o, lawAvg (List.ofFn W' ++ (B₁ ++ (B₂ ++ y))).get (fun U => parProb test U o) =
          (test.M o * chanList p r α (B₂ ++ y)
            (chanList p r α B₁ (chanList p r α (List.ofFn W') test.ρ))).trace.re :=
        fun o => by
          rw [lawAvg_parProb, circChan_eq_chanList, List.ofFn_get, chanList_append, chanList_append]
      have e2 : ∀ o, haarLaw (fun U => parProb test U o) = (test.M o * haarCE p r α test.ρ).trace.re :=
        fun o => haarLaw_parProb p r test o
      show (1 / 2 : ℝ) * ∑ o, |lawAvg (List.ofFn W' ++ (B₁ ++ (B₂ ++ y))).get (fun U => parProb test U o) -
        haarLaw (fun U => parProb test U o)| ≤ θ
      simp only [e1, e2]
      rw [hsqt] at h
      linarith
  have e : lawAvg (q := q) (List.ofFn W' ++ (B₁ ++ (B₂ ++ y))).get =
      lawAvg (List.ofFn W ++ (x ++ (B₁ ++ B₂ ++ y))).get := by
    refine lawAvg_eq_of_ofFn_eq ?_
    rw [List.ofFn_get, List.ofFn_get, hlW']
    simp only [List.append_assoc]
  rwa [e] at hmain

/-- The logarithms of the target `t = θ²/16` and of `max 4 z⁻¹`, `z = θ²/(64 k²)`, in terms of `log (2nk/θ)`. -/
theorem seed_logs (hk : 2 ≤ k) (hn : 2 ≤ n) {θ t z : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (ht : t = θ ^ 2 / 16)
    (hz : z = 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2) :
    Real.log (2 * n * k / t) ≤ 3 * Real.log (2 * n * k / θ) ∧ 0 ≤ Real.log (2 * n * k / t) ∧
      Real.log (max 4 z⁻¹) ≤ 4 * Real.log (2 * n * k / θ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    have : θ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hθ.le hθ2 2
    rw [ht]; linarith
  have hX : (0 : ℝ) < 2 * n * k / θ := by positivity
  have hX8 : 8 * k / θ ≤ 2 * n * k / θ * 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hθ.le
  have hXbig : 16 ≤ 2 * n * k / θ := by
    rw [le_div_iff₀ hθ]; nlinarith
  have hlogt : Real.log (2 * n * k / t) ≤ 3 * Real.log (2 * n * k / θ) := by
    have h : (2 * n * k / t : ℝ) ≤ (2 * n * k / θ) ^ 3 := by
      have e : (2 * n * k / t : ℝ) = (2 * n * k / θ) * (16 / θ) := by
        rw [ht]; field_simp
      have h16 : 16 / θ ≤ (2 * n * k / θ) ^ 2 := by
        have h1 : 16 / θ ≤ 16 * (2 * n * k / θ) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith) hθ.le
        refine h1.trans ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right hXbig hX.le
      rw [e, pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_left h16 hX.le
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have hlogt0 : 0 ≤ Real.log (2 * n * k / t) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ ht0]
    nlinarith
  have hD : max 4 z⁻¹ = (8 * k / θ) ^ 2 := by
    have e : z⁻¹ = (8 * k / θ) ^ 2 := by
      rw [hz]; field_simp; ring
    rw [e]
    refine max_eq_right ?_
    have h : (2 : ℝ) ≤ 8 * k / θ := by
      rw [le_div_iff₀ hθ]; nlinarith
    nlinarith
  have hlogD : Real.log (max 4 z⁻¹) ≤ 4 * Real.log (2 * n * k / θ) := by
    rw [hD, Real.log_pow, Nat.cast_ofNat]
    have h : (8 * k / θ : ℝ) ≤ (2 * n * k / θ) ^ 2 := by
      refine hX8.trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) hX.le
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Nat.cast_ofNat] at h'
    linarith
  exact ⟨hlogt, hlogt0, hlogD⟩

/-- The factor `l³ (g G)²` of `sweepC`, `l = 1 + log q` and `G = 1 + log g`, dominates the factors of the lower-order
terms of the count. -/
theorem sweepC_factors {l G x : ℝ} (hl : 1 ≤ l) (hG : 1 ≤ G) (hx : 1 ≤ x) :
    1 ≤ l ^ 3 * (x * G) ^ 2 ∧ x ^ 2 ≤ l ^ 3 * (x * G) ^ 2 ∧ l ^ 2 * G ≤ l ^ 3 * (x * G) ^ 2 ∧
      l ^ 2 * x ^ 2 ≤ l ^ 3 * (x * G) ^ 2 ∧ l ^ 2 * x ^ 2 * G ≤ l ^ 3 * (x * G) ^ 2 := by
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have h : l ^ 2 * x ^ 2 * G ≤ l ^ 3 * (x * G) ^ 2 := by
    have h1 := le_mul_of_one_le_right (show 0 ≤ l ^ 2 * x ^ 2 * G by positivity) (one_le_mul_of_one_le_of_one_le hl hG)
    exact h1.trans_eq (by ring)
  have h2 : l ^ 2 * x ^ 2 ≤ l ^ 2 * x ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
  have h3 : x ^ 2 ≤ l ^ 2 * x ^ 2 := le_mul_of_one_le_left (by positivity) hl2
  have h4 : l ^ 2 * G ≤ l ^ 2 * x ^ 2 * G :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hx2) (by positivity)
  exact ⟨hx2.trans (h3.trans (h2.trans h)), h3.trans (h2.trans h), h4.trans h, h2.trans h, h⟩

/-- `ordSweepsC ≤ 11059202 (1 + log q)² g²` for path gap at least `1/5`. -/
theorem ordSweepsC_le (hq : 2 ≤ q) (hg : 1 ≤ g) {γ : ℝ} (hγ : 1 / 5 ≤ γ) :
    ordSweepsC q g γ ≤ 11059202 * ((1 + Real.log q) ^ 2 * (g : ℝ) ^ 2) := by
  have hl : 1 ≤ 1 + Real.log q := by linarith only [rs_log_q_nonneg hq]
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
  have h1 := mul_le_mul_of_nonneg_right (pk_locC_le hq hγ) (zero_le_one.trans hg2)
  have h2 : 1 ≤ (1 + Real.log q) * (g : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hl hg2
  have h3 : 1 + 3456 * locC q γ * (g : ℝ) ^ 2 ≤ 11059201 * ((1 + Real.log q) * (g : ℝ) ^ 2) := by
    linarith only [h1, h2]
  have h4 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hl)
  have h5 : 1 ≤ (1 + Real.log q) ^ 2 * (g : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hg2
  unfold ordSweepsC
  linarith only [h4, h5]

/-- `smallSweepsC ≤ 154 (1 + log q) g²` for path gap at least `1/5`. -/
theorem smallSweepsC_le (hq : 2 ≤ q) (hg : 1 ≤ g) {γ : ℝ} (hγ : 1 / 5 ≤ γ) :
    smallSweepsC q g γ ≤ 154 * ((1 + Real.log q) * (g : ℝ) ^ 2) := by
  have hx := rs_log_q_nonneg hq
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
  have h1 := mul_le_mul_of_nonneg_left (sweep_log_inv_le hg hγ).2 (show 0 ≤ 3 * Real.log q + 2 by linarith only [hx])
  have h2 : 1 ≤ (1 + Real.log q) * (g : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith only [hx]) hg2
  have h3 : (3 * Real.log q + 2) * (51 * (g : ℝ) ^ 2) ≤ 153 * ((1 + Real.log q) * (g : ℝ) ^ 2) := by
    linarith only [hg2]
  unfold smallSweepsC
  rw [mul_one_div] at h1
  linarith only [h1, h2, h3]

/-- **The number of sweeps** for the target `θ` and Bell weights that start at most `max 4 ζ⁻¹ · α^|A|`, where `ζ` is at least
`θ² / (64 k²)`. Either `n` is so small that `N` sweeps give the middle conclusion with any seed, or there are counts as in
`SweepCount`. In both cases the total is at most `sweepC q g / 40 · k log(2k) log(2nk/θ)`. -/
theorem exists_sweepCount (hq : 2 ≤ q) (hg : 1 ≤ g) (hk : 2 ≤ k) (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) {t ζ : ℝ} (ht : t = θ ^ 2 / 16)
    (hζ : 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2 ≤ ζ) :
    (∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ sweepC q g / 40 * rowA k n θ ∧
      ∀ z : ℝ, MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 z) ∨
    ∃ (γ : ℝ) (L No T₁ E : ℕ), 0 < γ ∧ PathGapGe q k γ ∧ SweepCount q k g t (max 4 ζ⁻¹) G L No T₁ E ∧
      ((T₁ + E + mwN2 k g γ θ : ℕ) : ℝ) ≤ sweepC q g / 40 * rowA k n θ := by
  classical
  have hgap := pathGapGe_value hq k
  have hγ5 := one_fifth_le_pathGapGe_value hq
  generalize ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) = γ at hgap hγ5
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) hγ5
  have hx := rs_log_q_nonneg hq
  have hG := one_le_one_add_log hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨hY1, hY2, hY3, hY4, hY5⟩ := sweepC_factors (show 1 ≤ 1 + Real.log q by linarith only [hx]) hG hg1
  obtain ⟨hΛ1, hL1, hLΛ, -⟩ := mw_logs hk hn hθ hθ2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsC : sweepC q g / 40 * rowA k n θ = 2000000000000 * ((1 + Real.log q) ^ 3 * (g * (1 + Real.log g)) ^ 2 *
      (k * Real.log (2 * k) * Real.log (2 * n * k / θ))) := by
    unfold sweepC rowA
    ring
  rw [hsC]
  -- `P = k log(2k) log(2nk/θ)` and `Y`, the factor of `sweepC`
  have hP1 : Real.log (2 * n * k / θ) ≤ k * Real.log (2 * k) * Real.log (2 * n * k / θ) :=
    le_mul_of_one_le_left (by linarith only [hΛ1]) (one_le_mul_of_one_le_of_one_le (by linarith only [hk']) hL1)
  have hP2 : k * Real.log (2 * n * k / θ) ≤ k * Real.log (2 * k) * Real.log (2 * n * k / θ) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hk']) hL1) (by linarith only [hΛ1])
  have hl0 : 0 ≤ 1 + Real.log q := by linarith only [hx]
  have hG0 : 0 ≤ 1 + Real.log g := by linarith only [hG]
  have hΛ0 : 0 ≤ Real.log (2 * n * k / θ) := by linarith only [hΛ1]
  have hL0 : 0 ≤ Real.log (2 * k) := by linarith only [hL1]
  set Y : ℝ := (1 + Real.log q) ^ 3 * (g * (1 + Real.log g)) ^ 2 with hY
  set P : ℝ := k * Real.log (2 * k) * Real.log (2 * n * k / θ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hY0 : 0 ≤ Y := zero_le_one.trans hY1
  have hW1 : 1 ≤ Y * P := one_le_mul_of_one_le_of_one_le hY1 (hΛ1.trans hP1)
  by_cases hsmall : (n : ℝ) ≤ 12006 * ((1 + Real.log q) * (1 + Real.log g)) * Real.log (2 * n * k / θ)
  · obtain ⟨N₀, hN₀, h⟩ := (middleWinAt_smallN_sweeps q g γ (12006 * ((1 + Real.log q) * (1 + Real.log g))) hq hg hγ
      (by positivity)).2 k n θ G hk hn hθ hθ2 hgap hsmall
    refine Or.inl ⟨max N₀ 1, le_max_right _ _, ?_, fun z => h _ (le_max_left _ _) z⟩
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (hN₀.trans ?_) (by linarith only [hW1])
    have h1 : 12006 * ((1 + Real.log q) * (1 + Real.log g)) + 1 ≤ 12007 * ((1 + Real.log q) * (1 + Real.log g)) := by
      linarith only [one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + Real.log q by linarith only [hx]) hG]
    have h2 := mul_le_mul (smallSweepsC_le hq hg hγ5) h1 (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hP0
    have h4 := mul_le_mul_of_nonneg_right hY5 hP0
    have h5 : 0 ≤ Y * P := by linarith only [hW1]
    calc _ = smallSweepsC q g γ * (12006 * ((1 + Real.log q) * (1 + Real.log g)) + 1) * P := by rw [hP]; ring
      _ ≤ _ := h3
      _ = 1849078 * ((1 + Real.log q) ^ 2 * (g : ℝ) ^ 2 * (1 + Real.log g) * P) := by ring
      _ ≤ _ := by linarith only [h4, h5]
  push Not at hsmall
  obtain ⟨z, hz⟩ : ∃ v, v = 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    have : θ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hθ.le hθ2 2
    rw [ht]; linarith
  obtain ⟨hlogt, hlogt0, hlogz⟩ := seed_logs hk hn hθ hθ2 ht hz
  have hz0 : 0 < z := by
    have hk0 : (0 : ℝ) < k := by linarith only [hk']
    rw [hz]; positivity
  have hlogD : Real.log (max 4 ζ⁻¹) ≤ 4 * Real.log (2 * n * k / θ) := by
    have h1 : ζ⁻¹ ≤ z⁻¹ := inv_anti₀ hz0 (hz.trans_le hζ)
    have h2 : (0 : ℝ) < max 4 ζ⁻¹ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (Real.log_le_log h2 (max_le_max le_rfl h1)).trans hlogz
  have hLb : (qsL n q k g γ t : ℝ) ≤
      12006 * ((1 + Real.log q) * (1 + Real.log g)) * Real.log (2 * n * k / θ) := by
    refine (qsL_le hq hk hg hγ5 (by omega) ht0 ht1).trans ?_
    have h := mul_le_mul_of_nonneg_left hlogt (mul_nonneg hl0 hG0)
    linarith only [h]
  have hLn : qsL n q k g γ t ≤ n := by exact_mod_cast hLb.trans hsmall.le
  have hpf : 2 * pfW q k ≤ n := by
    have h1 : Real.log (2 * n * k / θ) ≤ (1 + Real.log q) * (1 + Real.log g) * Real.log (2 * n * k / θ) :=
      le_mul_of_one_le_left hΛ0 (one_le_mul_of_one_le_of_one_le (by linarith only [hx]) hG)
    have h2 : (2 : ℝ) * pfW q k ≤ n := by linarith only [pfW_le_twelve_log hq hk, hLΛ, h1, hsmall, hΛ0]
    exact_mod_cast h2
  obtain ⟨No, hNo, hord⟩ := secLe_ordinary_sweepSharp q g γ hq hγ k n t G hk hn ht0 ht1 hconn hgap hpf
  obtain ⟨T₁, hT₁⟩ : ∃ v, v = ⌈3 * (k : ℝ) * (Real.log (max 4 ζ⁻¹) + 2 * qsL n q k g γ t * Real.log q)⌉₊ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, v = max (max (qsN n q k g γ t) No) 1 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ le_max_right _ _
  have hlogD0 : 0 ≤ Real.log (max 4 ζ⁻¹) := Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
  -- the number of sweeps
  have hlogtP : k * Real.log (2 * k) * Real.log (2 * n * k / t) ≤ 3 * P := by
    have h := mul_le_mul_of_nonneg_left hlogt (show 0 ≤ k * Real.log (2 * k) by positivity)
    rw [hP]
    linarith only [h]
  have hT₁b : (T₁ : ℝ) ≤ 72049 * (Y * P) := by
    have h1 : 2 * (qsL n q k g γ t : ℝ) * Real.log q ≤
        24012 * ((1 + Real.log q) ^ 2 * (1 + Real.log g) * Real.log (2 * n * k / θ)) := by
      have h := mul_le_mul hLb (show Real.log q ≤ 1 + Real.log q by linarith only) hx (by positivity)
      linarith only [h]
    have h2 : Real.log (2 * n * k / θ) ≤ (1 + Real.log q) ^ 2 * (1 + Real.log g) * Real.log (2 * n * k / θ) :=
      le_mul_of_one_le_left hΛ0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hx])) hG)
    have h3 : Real.log (max 4 ζ⁻¹) + 2 * qsL n q k g γ t * Real.log q ≤
        24016 * ((1 + Real.log q) ^ 2 * (1 + Real.log g) * Real.log (2 * n * k / θ)) := by
      linarith only [h1, h2, hlogD]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3 * (k : ℝ) by positivity)
    have h5 : (1 + Real.log q) ^ 2 * (1 + Real.log g) * (k * Real.log (2 * n * k / θ)) ≤ Y * P :=
      mul_le_mul hY3 hP2 (by positivity) hY0
    have h6 : 3 * (k : ℝ) * (Real.log (max 4 ζ⁻¹) + 2 * qsL n q k g γ t * Real.log q) ≤ 72048 * (Y * P) := by
      linarith only [h4, h5]
    have h7 := ma_ceil_le h6 (by linarith only [hW1])
    rw [← hT₁] at h7
    linarith only [h7, hW1]
  have hNq : (qsN n q k g γ t : ℝ) ≤ 1530000000000 * (Y * P) := by
    have h := mul_le_mul_of_nonneg_left hlogtP hY0
    have h' := qsN_le hq hk hg hγ5 (by omega : 1 ≤ n) ht0 ht1
    linarith only [h, h']
  have hNo' : (No : ℝ) ≤ 33177606 * (Y * P) := by
    have h1 := mul_le_mul ((ordSweepsC_le hq hg hγ5).trans (mul_le_mul_of_nonneg_left hY4 (by norm_num))) hlogtP
      (by positivity) (by positivity)
    linarith only [h1, hNo]
  have hEb : (E : ℝ) ≤ qsN n q k g γ t + No + 1 := by
    exact_mod_cast (show E ≤ qsN n q k g γ t + No + 1 by omega)
  have hMb : (mwN2 k g γ θ : ℝ) ≤ 103 * (Y * P) := by
    have h1 := mwN2_le (k := k) (n := n) (g := g) (γ := γ) hg hγ hk hn hθ hθ2
    have h2 : 2 / Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) + 1 ≤ 103 * Y := by
      have h3 := (sweep_log_inv_le hg hγ5).2
      rw [div_eq_mul_one_div 2]
      linarith only [h3, hY1, hY2]
    have h4 := mul_le_mul h2 hP1 hΛ0 (by positivity)
    linarith only [h1, h4]
  have hS : SweepCount q k g t (max 4 ζ⁻¹) G (qsL n q k g γ t) No T₁ E :=
    { one_le := hE1
      ord_le := by omega
      weights := by rw [hT₁]; exact Nat.le_ceil _
      mixed := fun r r' hrk Bs' hBs' α _ _ ρ₀ hρ₀ htr hcap' =>
        qsec_sweep_sharp_of_cap hq hk hγ hgap ht0 hconn (by omega) hLn hBs' hρ₀ htr hcap' (by omega) hE1
      ordinary := hord }
  refine Or.inr ⟨γ, qsL n q k g γ t, No, T₁, E, hγ, hgap, hS, ?_⟩
  push_cast
  linarith only [hT₁b, hEb, hNq, hNo', hMb, hW1]

/-- **`MiddleSweepSeed` holds**: seed error `θ² / (64 k²)`. -/
theorem middleSweepSeed : MiddleSweepSeed := by
  intro q g hq hg k n θ G hk hn hθ hθ2 hconn
  rw [show θ ^ 2 / (64 * (k : ℝ) ^ 2) = 1 / 64 * θ ^ 2 / (k : ℝ) ^ 2 by ring]
  obtain ⟨t, ht⟩ : ∃ v, v = θ ^ 2 / 16 := ⟨_, rfl⟩
  rcases exists_sweepCount hq hg hk hn hθ hθ2 hconn ht le_rfl with ⟨N, -, hN, h⟩ | ⟨γ, L, No, T₁, E, hγ, hgap, hS, hN⟩
  · exact ⟨N, hN, h _⟩
  · exact ⟨T₁ + E + mwN2 k g γ θ, hN, middleWinAt_of_blockDecay hq hg hγ hk hn hθ hθ2 hconn hgap ht rfl hS⟩

end StrongKDesign

end
