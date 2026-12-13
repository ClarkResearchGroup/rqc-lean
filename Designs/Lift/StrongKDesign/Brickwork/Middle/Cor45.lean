import StrongKDesign.Middle.Gluing
import StrongKDesign.Middle.PathBlock
import StrongKDesign.Middle.Recursion
import StrongKDesign.Brickwork.Middle.Reduction

/-!
# Eisert Cor 4.5 on matrices: the forward entropy bound for brickwork

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P7; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
Corollary 4.5 and the small-system case. This file instantiates the real-number recursion of
`StrongKDesign/Middle/Recursion.lean` (`midCor45_large`, `midCor45_small`) with
`x_s = D(ρ_s‖E ρ_s)`, where `ρ_s` is the state after `s` brickwork sweeps and `E = haarCE` is the global twirl.
The per-sweep inequalities come from:
* P6 (`sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy`, Lemma 4.2, Jensen–Shannon route):
  `σ_s ≤ midPsweep (x_s − x_{s+1})`,
  with `σ_s` the sum over the snake edges of `D(ρ_{s+1}‖E_e ρ_{s+1})`, since `x_s = S(E ρ) − S(ρ_s)`
  (Eisert (4.6), `E ρ_s = E ρ`). Monotonicity `x_{s+1} ≤ x_s` follows from the same inequality.
* P5 (`Drel_haarCE_le_sum_blocks_midEll`, Lemma 4.4, ordinary sectors) and P4 (`Drel_snakeBlock_le_Kblk`,
  Lemma 4.3) on the blocks of the snake, through the bridge `regionCE (range s) = blockTwirl s`: on a large system
  (`2ℓ ≤ n`), `x_{s+1} ≤ 2 midKblk σ_s + midTmin/16` (each snake edge lies in at most two blocks).
* small system (`n < 2ℓ`, any sector): the whole snake is one block, `x_{s+1} ≤ midKblk σ_s`.
* the index bound `x_0 ≤ 2 n (p + p') log q ≤ 2 k n log q` (Eisert (4.8)) from `Rqc.Drel_groupTwirl_le_log`.

## Main results

* `regionCE_eq_blockTwirl`: the region twirl over the sites `B = s(Fin b)` is the block twirl of `s`;
  `regionCE_pathSites_eq_blockTwirl`, `haarCE_eq_blockTwirl_snake` for snake intervals and for the whole snake.
* `Drel_blockTwirl_le_index`, `Drel_haarCE_le_index`: `D(ρ‖E_B ρ) ≤ 2 b (p + p') log q`.
* `Drel_blockTwirl_snakeInterval_le`: Lemma 4.3 on a snake interval in every sector, including `p + p' = 0`.
* `sum_blocks_le_two_mul`: a sum over the blocks of the sums over their edges is at most twice the edge sum.
* `Drel_haarCE_le_edgeSum_large` (ordinary sectors, `2ℓ ≤ n`) and `Drel_haarCE_le_edgeSum_small` (`n < 2ℓ`).
* `brickState_succ`, `edgeSum_le_midPsweep_mul`: P6 for the sweep `s` located inside brickwork of depth `2D(s+1)`.
* **`Drel_brickState_le_large`**, **`Drel_brickState_le_small`**: `D(ρ_N‖E ρ_N) ≤ midTmin` after `N ≥ Nmid` sweeps
  (ordinary sector, large system) and `≤ midTmin / 2` after `N ≥ midNord` sweeps (small system, any sector).
* **`entropyLe_brickwork_ordinary`**, **`entropyLe_brickwork_small`**, `entropyLe_zero_sector`: the forward bound
  `EntropyLe (L^D) q p p' (l ++ brickwork L D (2Ds) σ) θ` of `middleBrickwork_of_entropy` for every prefix `l`.
  The mixed sectors `p, p' ≥ 1` on large systems are treated in `StrongKDesign/Middle/SectorInduction.lean`
  (`middleBrickwork_of_inputs`).

Throughout, `Δ` bounds the path gap for paths of ALL lengths (`PathGapGe q k Δ`), not just long ones. The sweep
constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## The region twirl of a block is the block twirl -/

section Bridge

variable {n b q : ℕ} (s : Fin b ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, s j = k)
include hB

/-- The positions of the block `s` as the sites of the region `B = s(Fin b)`. -/
def blockSiteEquiv : Fin b ≃ ↥B :=
  Equiv.ofBijective (fun j => ⟨s j, (hB _).2 ⟨j, rfl⟩⟩)
    ⟨fun j j' h => s.injective (congrArg Subtype.val h), fun k => by
      obtain ⟨j, hj⟩ := (hB k.1).1 k.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- Block configurations as configurations of the region `B = s(Fin b)`. -/
def blockConfEquiv : Reg b q ≃ (↥B → Fin q) := Equiv.arrowCongr (blockSiteEquiv s hB) (Equiv.refl _)

theorem blockConfEquiv_symm_restrictB (z : Reg n q) :
    (blockConfEquiv (q := q) s hB).symm (restrictB B z) = fun j => z (s j) := rfl

theorem agreeOff_iff_outSite {x y : Reg n q} : AgreeOff B x y ↔ ∀ o : OutSite s, x o.1 = y o.1 :=
  ⟨fun h o => h o.1 fun hm => by
      obtain ⟨j, hj⟩ := (hB _).1 hm
      exact o.2 j hj,
    fun h k hk => h ⟨k, fun j hj => hk ((hB k).2 ⟨j, hj⟩)⟩⟩

/-- A block operator is the region operator of its reindexing. -/
theorem embedBlock_eq_embedRegion (U : Matrix (Reg b q) (Reg b q) ℂ) :
    embedBlock s U = embedRegion B (Matrix.reindex (blockConfEquiv s hB) (blockConfEquiv s hB) U) := by
  ext x y
  rw [embedBlock_apply']
  simp only [embedRegion, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockConfEquiv_symm_restrictB]
  by_cases h : AgreeOff B x y
  · rw [ite_eq_left ((agreeOff_iff_outSite s hB).1 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h ((agreeOff_iff_outSite s hB).2 h'), ite_eq_right h, mul_zero]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Bridge P5 ↔ P4**: the region twirl over the sites `B = s(Fin b)` is the block twirl of `s`. -/
theorem regionCE_eq_blockTwirl : regionCE (q := q) p p' α B = blockTwirl s p p' α := by
  set e := blockConfEquiv (q := q) s hB
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (↥B → Fin q)) (haar (Reg b q)) ?_ ?_ X
  · intro u
    refine ⟨⟨Matrix.reindex e.symm e.symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ),
      Rqc.reindex_mem_unitary e.symm u.2⟩, ?_⟩
    show parRep p p' (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) = _
    have hre : Matrix.reindex e e (Matrix.reindex e.symm e.symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) = u := by
      ext i j
      simp
    rw [coe_blockRep, embedBlock_eq_embedRegion s hB]
    exact congrArg (fun M => parRep p p' (embedRegion B M) ⊗ₖ (1 : Matrix α α ℂ)) hre.symm
  · intro U
    refine ⟨⟨Matrix.reindex e e (U : Matrix (Reg b q) (Reg b q) ℂ), Rqc.reindex_mem_unitary e U.2⟩, ?_⟩
    rw [coe_blockRep, embedBlock_eq_embedRegion s hB]
    rfl

end Bridge

section BlockIndex

variable {n b q : ℕ} (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The block twirl is a conditional expectation of index at most `(q^{b(p+p')})²`:
`D(ρ‖E_B ρ) ≤ 2 b (p + p') log q` for a density matrix `ρ ≻ 0` (`q ≥ 1`). -/
theorem Drel_blockTwirl_le_index (hq : 1 ≤ q)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (blockTwirl s p p' α ρ) ≤ 2 * ((b * (p + p') : ℕ) : ℝ) * Real.log q := by
  have h1 := Rqc.Drel_groupTwirl_le_log (haar (Reg b q)) (blockRep s p p' α) hρ htr
  have h2 := twirlDim_blockRep_le (q := q) s p p' α
  refine h1.trans ?_
  have hR : Real.log (((q ^ (b * (p + p'))) ^ 2 : ℕ) : ℝ) = 2 * ((b * (p + p') : ℕ) : ℝ) * Real.log q := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [← hR]
  rcases Nat.eq_zero_or_pos (Rqc.twirlDim (blockRep (q := q) s p p' α)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ (by omega))))
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h2)

end BlockIndex

/-! ## Snake intervals -/

section SnakeBridge

variable {L D q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The sites at the snake positions `[a, c)` are the image of the snake interval of length `c − a`. -/
theorem mem_pathSites_iff_exists {a c : ℕ} (hac : a ≤ c) (hc : c ≤ L ^ D) (k : Fin (L ^ D)) :
    k ∈ pathSites L D a c ↔ ∃ j, snakeInterval L D a (c - a) (by omega) j = k := by
  rw [mem_pathSites_iff_symm]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨((snake L D).symm k).1 - a, by omega⟩, ?_⟩
    show snake L D ⟨a + (((snake L D).symm k).1 - a), _⟩ = k
    have e : (⟨a + (((snake L D).symm k).1 - a), by omega⟩ : Fin (L ^ D)) = (snake L D).symm k :=
      Fin.ext (by simp only; omega)
    rw [e, Equiv.apply_symm_apply]
  · rintro ⟨j, rfl⟩
    show a ≤ ((snake L D).symm (snake L D ⟨a + j, _⟩)).1 ∧ ((snake L D).symm (snake L D ⟨a + j, _⟩)).1 < c
    rw [Equiv.symm_apply_apply]
    have := j.2
    simp only
    omega

/-- The region twirl over the snake positions `[a, c)` is the block twirl of the snake interval. -/
theorem regionCE_pathSites_eq_blockTwirl {a c : ℕ} (hac : a ≤ c) (hc : c ≤ L ^ D) :
    regionCE (q := q) p p' α (pathSites L D a c) = blockTwirl (snakeInterval L D a (c - a) (by omega)) p p' α :=
  regionCE_eq_blockTwirl _ (mem_pathSites_iff_exists hac hc) p p' α

/-- The global twirl is the block twirl of the whole snake. -/
theorem haarCE_eq_blockTwirl_snake :
    haarCE (n := L ^ D) (q := q) p p' α = blockTwirl (snakeInterval L D 0 (L ^ D) (by omega)) p p' α := by
  rw [haarCE_eq_regionCE_univ]
  refine regionCE_eq_blockTwirl _ (fun k => ⟨fun _ => ⟨⟨((snake L D).symm k).1, ((snake L D).symm k).2⟩, ?_⟩,
    fun _ => Finset.mem_univ k⟩) p p' α
  show snake L D ⟨0 + ((snake L D).symm k).1, _⟩ = k
  have e : (⟨0 + ((snake L D).symm k).1, by omega⟩ : Fin (L ^ D)) = (snake L D).symm k :=
    Fin.ext (by simp only; omega)
  rw [e, Equiv.apply_symm_apply]

/-- **Index bound (Eisert (4.8))**: `D(ρ‖E ρ) ≤ 2 n (p + p') log q` for the global twirl, `n = L^D`. -/
theorem Drel_haarCE_le_index (hq : 1 ≤ q)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * ((L ^ D * (p + p') : ℕ) : ℝ) * Real.log q := by
  rw [haarCE_eq_blockTwirl_snake]
  exact Drel_blockTwirl_le_index _ p p' α hq hρ htr

/-- The relative entropy to the gate twirl of the snake edge `j` (zero when `j + 1 ≥ n`). -/
def snakeEdgeDrel (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) (j : ℕ) : ℝ :=
  if h : j + 1 < L ^ D then Rqc.Drel ρ (gateCE p p' α (snakeEdge L D j h) ρ) else 0

theorem snakeEdgeDrel_nonneg {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (j : ℕ) : 0 ≤ snakeEdgeDrel p p' α ρ j := by
  unfold snakeEdgeDrel
  split_ifs with h
  · have hE := posDef_chanList p p' α [snakeEdge L D j h] hρ
    have hEt := trace_chanList p p' α [snakeEdge L D j h] ρ
    simp only [chanList_cons, chanList_nil] at hE hEt
    exact Rqc.Drel_nonneg hρ.posSemidef hE htr (by rw [hEt]; exact htr)
  · exact le_rfl

/-- The sum over the snake edges `Σ_{j < n − 1} D(ρ‖E_j ρ)` (the `σ` of P6). -/
def edgeSum (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) : ℝ :=
  ∑ j : Fin (L ^ D - 1), Rqc.Drel ρ (gateCE p p' α (snakeEdge L D j (by omega)) ρ)

theorem edgeSum_eq_sum_range (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) :
    edgeSum p p' α ρ = ∑ j ∈ Finset.range (L ^ D - 1), snakeEdgeDrel p p' α ρ j := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [snakeEdgeDrel, dite_eq_left (by have := j.2; omega)]

theorem edgeSum_nonneg {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) : 0 ≤ edgeSum p p' α ρ := by
  rw [edgeSum_eq_sum_range]
  exact Finset.sum_nonneg fun j _ => snakeEdgeDrel_nonneg p p' α hρ htr j

/-- **Eisert Lemma 4.3 on a snake interval, every sector.** For `2 ≤ b ≤ 3ℓ`, `p + p' ≤ k`, `PathGapGe q k Δ` with
`Δ > 0` (paths of all lengths): `D(ρ‖E_B ρ) ≤ ((12 k ℓ log q + 3)/Δ + 4) Σ_{a ≤ j < a + b − 1} D(ρ‖E_j ρ)`.
The sector `p + p' = 0` follows from the index bound. -/
theorem Drel_blockTwirl_snakeInterval_le {k : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : p + p' ≤ k) {a b ℓ : ℕ} (hab : a + b ≤ L ^ D) (hb : 2 ≤ b) (hbℓ : b ≤ 3 * ℓ)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (blockTwirl (snakeInterval L D a b hab) p p' α ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        ∑ j ∈ Finset.Ico a (a + b - 1), snakeEdgeDrel p p' α ρ j := by
  have hsum : ∑ j ∈ Finset.Ico a (a + b - 1), snakeEdgeDrel p p' α ρ j =
      ∑ i : Fin (b - 1), Rqc.Drel ρ (gateCE p p' α (snakeEdge L D (a + i) (by have := i.2; omega)) ρ) := by
    rw [Finset.sum_Ico_eq_sum_range, show a + b - 1 - a = b - 1 by omega, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [snakeEdgeDrel, dite_eq_left (by have := i.2; omega)]
  rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
  · have h1 := Drel_blockTwirl_le_index (snakeInterval L D a b hab) p p' α hq hρ htr
    rw [h0, mul_zero, Nat.cast_zero, mul_zero, zero_mul] at h1
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have hK : 0 ≤ (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4 := by positivity
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico a (a + b - 1)) =>
      snakeEdgeDrel_nonneg p p' α hρ htr j
    exact h1.trans (mul_nonneg hK h2)
  · rw [hsum]
    exact Drel_snakeBlock_le_Kblk p p' α hq hΔ hgap hr hpk hab hb hbℓ
      (fun i => (parRepA p p' α).comp (gateRep (snakeEdge L D (a + i) (by have := i.2; omega))))
      (fun i u => rfl) hρ htr

end SnakeBridge

/-! ## Counting the blocks of an edge -/

/-- Each path edge lies in at most two blocks: for `f ≥ 0`,
`Σ_{i < m − 1} Σ_{tileStart i ≤ j < tileStart (i+2) − 1} f j ≤ 2 Σ_{j < n − 1} f j`. -/
theorem sum_blocks_le_two_mul (n ℓ : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i ∈ Finset.range (n / ℓ - 1), ∑ j ∈ Finset.Ico (tileStart n ℓ i) (tileStart n ℓ (i + 2) - 1), f j ≤
      2 * ∑ j ∈ Finset.range (n - 1), f j := by
  have hin : ∀ i, ∑ j ∈ Finset.Ico (tileStart n ℓ i) (tileStart n ℓ (i + 2) - 1), f j =
      ∑ j ∈ Finset.range (n - 1),
        if tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2) then f j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    have := tileStart_le (n := n) (ℓ := ℓ) (i + 2)
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [hin]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.range (n / ℓ - 1)).filter fun i =>
      tileStart n ℓ i ≤ j ∧ j + 1 < tileStart n ℓ (i + 2)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_blocks_of_edge_le j
  exact mul_le_mul_of_nonneg_right hc (hf j)

/-! ## The static inequalities: gluing and blocks -/

section Static

variable {L D q k : ℕ} {Δ θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lemmas 4.4 and 4.3 on a large system, ordinary sectors**: for `2ℓ ≤ n` (`ℓ = midEll`), `p = 0 ∨ p' = 0`,
`p + p' ≤ k`, `PathGapGe q k Δ` (paths of ALL lengths), and `ρ ≻ 0` of trace one:
`D(ρ‖E ρ) ≤ 2 midKblk Σ_{j < n − 1} D(ρ‖E_j ρ) + midTmin / 16` (factor 2: each edge lies in at most two blocks). -/
theorem Drel_haarCE_le_edgeSum_large (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * midKblk L D q k Δ θ * edgeSum p p' α ρ + midTmin k θ / 16 := by
  set ℓ := midEll L D q k θ with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_midEll hq hk hL hD hθ hθ2
  have hglue := Drel_haarCE_le_sum_blocks_midEll hq hk hL hD hθ hθ2 hn p p' hs hpk α hρ htr
  set g : ℕ → ℝ := fun i =>
    ∑ j ∈ Finset.Ico (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 2) - 1), snakeEdgeDrel p p' α ρ j
  have hblock : ∀ i : Fin (L ^ D / ℓ - 1),
      Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) ≤ midKblk L D q k Δ θ * g i := by
    intro i
    have hi : (i : ℕ) + 1 < L ^ D / ℓ := by have := i.2; omega
    have hsz := block_size (n := L ^ D) hℓ hi
    have hm : tileStart (L ^ D) ℓ i ≤ tileStart (L ^ D) ℓ (i + 2) := tileStart_mono (by omega)
    have hc : tileStart (L ^ D) ℓ (i + 2) ≤ L ^ D := tileStart_le _
    rw [blockSites, regionCE_pathSites_eq_blockTwirl p p' α hm hc]
    have h := Drel_blockTwirl_snakeInterval_le p p' α (k := k) (by omega) hΔ hgap hpk
      (show tileStart (L ^ D) ℓ i + (tileStart (L ^ D) ℓ (i + 2) - tileStart (L ^ D) ℓ i) ≤ L ^ D by omega)
      (by omega) (show _ ≤ 3 * ℓ by omega) hρ htr
    rwa [show tileStart (L ^ D) ℓ i + (tileStart (L ^ D) ℓ (i + 2) - tileStart (L ^ D) ℓ i) - 1 =
      tileStart (L ^ D) ℓ (i + 2) - 1 by omega] at h
  have hK : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have hsum : ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) ≤
      midKblk L D q k Δ θ * (2 * edgeSum p p' α ρ) := by
    refine (Finset.sum_le_sum fun i _ => hblock i).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range g, edgeSum_eq_sum_range]
    exact mul_le_mul_of_nonneg_left
      (sum_blocks_le_two_mul (L ^ D) ℓ _ (fun j => snakeEdgeDrel_nonneg p p' α hρ htr j)) hK
  linarith

/-- **Lemma 4.3 on a small system, every sector**: for `n < 2ℓ` (`ℓ = midEll`), `p + p' ≤ k`, `PathGapGe q k Δ`
(paths of ALL lengths), and `ρ ≻ 0` of trace one: `D(ρ‖E ρ) ≤ midKblk Σ_{j < n − 1} D(ρ‖E_j ρ)`. -/
theorem Drel_haarCE_le_edgeSum_small (hq : 2 ≤ q) (hL : 2 ≤ L) (hD : 1 ≤ D) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : L ^ D < 2 * midEll L D q k θ) (hpk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ midKblk L D q k Δ θ * edgeSum p p' α ρ := by
  have hn2 : 2 ≤ L ^ D := hL.trans (Nat.le_self_pow (by omega) L)
  rw [haarCE_eq_blockTwirl_snake]
  have h := Drel_blockTwirl_snakeInterval_le p p' α (k := k) (ℓ := midEll L D q k θ) (by omega) hΔ hgap hpk
    (show 0 + L ^ D ≤ L ^ D by omega) hn2 (by omega) hρ htr
  rw [edgeSum_eq_sum_range, Finset.range_eq_Ico, show 0 + L ^ D - 1 = L ^ D - 1 by omega] at *
  exact h

end Static

/-! ## Brickwork sweeps -/

section Sweeps

variable {L D q k : ℕ} {Δ θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Brickwork of depth `2D(s + 1)` is brickwork of depth `2Ds` followed by the sweep `s`. -/
theorem brickwork_two_mul_succ (σ : ℕ → Fin D × Fin 2) (s : ℕ) :
    brickwork L D (2 * D * (s + 1)) σ = brickwork L D (2 * D * s) σ ++ period L D σ s := by
  rw [brickwork, brickwork, period, List.range_eq_range', List.range_eq_range',
    show 2 * D * (s + 1) = 2 * D * s + 2 * D by ring, ← List.range'_append, List.flatMap_append]
  simp

/-- The state after `s` brickwork sweeps. -/
def brickState (σ : ℕ → Fin D × Fin 2) (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)
    (s : ℕ) : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ :=
  chanList p p' α (brickwork L D (2 * D * s) σ) ρ

theorem brickState_succ (σ : ℕ → Fin D × Fin 2)
    (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) (s : ℕ) :
    brickState p p' α σ ρ (s + 1) = chanList p p' α (period L D σ s) (brickState p p' α σ ρ s) := by
  rw [brickState, brickwork_two_mul_succ, chanList_append]
  rfl

theorem posDef_brickState (σ : ℕ → Fin D × Fin 2)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (s : ℕ) :
    (brickState p p' α σ ρ s).PosDef :=
  posDef_chanList p p' α _ hρ

theorem trace_brickState (σ : ℕ → Fin D × Fin 2)
    (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) (s : ℕ) :
    (brickState p p' α σ ρ s).trace = ρ.trace :=
  trace_chanList p p' α _ ρ

/-- `D(ρ_s‖E ρ_s) = S(E ρ) − S(ρ_s)` (Eisert (4.6), `E ρ_s = E ρ`). -/
theorem Drel_brickState_eq (σ : ℕ → Fin D × Fin 2)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (s : ℕ) :
    Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s)) =
      Rqc.vnEntropy (haarCE p p' α ρ) - Rqc.vnEntropy (brickState p p' α σ ρ s) := by
  have h := Rqc.Drel_groupTwirl_eq_vnEntropy_sub (haar (Reg (L ^ D) q)) (parRepA p p' α)
    (posDef_brickState p p' α σ hρ s).posSemidef (by rw [trace_brickState]; exact htr)
  have hE : haarCE p p' α (brickState p p' α σ ρ s) = haarCE p p' α ρ := haarCE_chanList p p' α _ ρ
  rw [← hE]
  exact h

theorem psweepJS_eq_midPsweep : psweepJS D q k = midPsweep D q k := psweepJS_eq D q k

/-- **P6 for the sweep `s` inside brickwork**: `σ_s ≤ midPsweep (x_s − x_{s+1})`, with
`σ_s = Σ_j D(ρ_{s+1}‖E_j ρ_{s+1})` and `x_s = D(ρ_s‖E ρ_s)`. The sweep constant `midPsweep` is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem edgeSum_le_midPsweep_mul (hL : 2 ≤ L) (hq : 1 ≤ q) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) (s : ℕ) :
    edgeSum p p' α (brickState p p' α σ ρ (s + 1)) ≤ midPsweep D q k *
      (Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s)) -
        Rqc.Drel (brickState p p' α σ ρ (s + 1)) (haarCE p p' α (brickState p p' α σ ρ (s + 1)))) := by
  have h := sum_Drel_snakeEdge_brickworkSweep_le_vnEntropy p p' α hL hσ s hq hpk
    (posDef_brickState p p' α σ hρ s) (by rw [trace_brickState]; exact htr)
  rw [← brickState_succ] at h
  rw [Drel_brickState_eq p p' α σ hρ htr, Drel_brickState_eq p p' α σ hρ htr, ← psweepJS_eq_midPsweep]
  have e : Rqc.vnEntropy (haarCE p p' α ρ) - Rqc.vnEntropy (brickState p p' α σ ρ s) -
      (Rqc.vnEntropy (haarCE p p' α ρ) - Rqc.vnEntropy (brickState p p' α σ ρ (s + 1))) =
      Rqc.vnEntropy (brickState p p' α σ ρ (s + 1)) - Rqc.vnEntropy (brickState p p' α σ ρ s) := by ring
  rw [e]
  exact h

theorem midPsweep_pos (hq : 1 ≤ q) (hD : 1 ≤ D) : 0 < midPsweep D q k := by
  unfold midPsweep midG
  have hg : (0 : ℝ) < ((4 * D - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * D - 2)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hq' : (0 : ℝ) < 5 + 104 / 5 * (k : ℝ) * Real.log q := by
    have : 0 ≤ 104 / 5 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
    linarith
  exact mul_pos (mul_pos (by norm_num) hq') (pow_pos hg 2)

/-- **Eisert Cor 4.5 on matrices, ordinary sector, large system.** For `2ℓ ≤ n` (`ℓ = midEll`, `n = L^D`),
`p = 0 ∨ p' = 0`, `p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0` (paths of ALL lengths), a brick order `σ`, and
`N ≥ Nmid` sweeps: every `ρ ≻ 0` of trace one satisfies `D(ρ_N‖E ρ_N) ≤ midTmin k θ`, `ρ_N` the state after the
brickwork of depth `2DN`. The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert
Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_large (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {N : ℕ}
    (hN : Nmid L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  set τ : ℕ → ℝ := fun s => edgeSum p p' α (brickState p p' α σ ρ (s + 1))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hsweep : ∀ s < N, τ s ≤ midPsweep D q k * (x s - x (s + 1)) := fun s _ =>
    edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
  have hmono : ∀ s < N, x (s + 1) ≤ x s := by
    intro s hs
    have h1 := hsweep s hs
    have h2 : 0 ≤ τ s := edgeSum_nonneg p p' α (hpd (s + 1)) (htrs (s + 1))
    have hP := midPsweep_pos (k := k) (by omega : 1 ≤ q) hD
    by_contra hc
    have : midPsweep D q k * (x s - x (s + 1)) < 0 := mul_neg_of_pos_of_neg hP (by linarith)
    linarith
  have hglue : ∀ s < N, x (s + 1) ≤ 2 * midKblk L D q k Δ θ * τ s + midTmin k θ / 16 := fun s _ =>
    Drel_haarCE_le_edgeSum_large p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk (hpd (s + 1)) (htrs (s + 1))
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef ((isCondExp_haarCE p p' α).posDef (hpd 0)) (htrs 0)
    (by rw [(isCondExp_haarCE p p' α).trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (p + p') ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have ht := midTmin_pos (k := k) hθ
  exact midCor45_large hq hk hL hD hθ hθ2 hΔ hK0 le_rfl midPsweep_nonneg le_rfl (by linarith) (by linarith) hx0
    hxI hN hmono hglue hsweep

/-- **Eisert Cor 4.5 on matrices, small system** (`n < 2ℓ`, `ℓ = midEll`, `n = L^D`), every sector `p + p' ≤ k`:
with `PathGapGe q k Δ`, `Δ > 0` (paths of ALL lengths), a brick order `σ` and `N ≥ midNord` sweeps (in particular
`N ≥ Nmid`), every `ρ ≻ 0` of trace one satisfies `D(ρ_N‖E ρ_N) ≤ midTmin k θ / 2`. The sweep constant
`midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_small (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : L ^ D < 2 * midEll L D q k θ)
    (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ / 2 := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  set τ : ℕ → ℝ := fun s => edgeSum p p' α (brickState p p' α σ ρ (s + 1))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hsweep : ∀ s < N, τ s ≤ midPsweep D q k * (x s - x (s + 1)) := fun s _ =>
    edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
  have hmono : ∀ s < N, x (s + 1) ≤ x s := by
    intro s hs
    have h1 := hsweep s hs
    have h2 : 0 ≤ τ s := edgeSum_nonneg p p' α (hpd (s + 1)) (htrs (s + 1))
    have hP := midPsweep_pos (k := k) (by omega : 1 ≤ q) hD
    by_contra hc
    have : midPsweep D q k * (x s - x (s + 1)) < 0 := mul_neg_of_pos_of_neg hP (by linarith)
    linarith
  have hblock : ∀ s < N, x (s + 1) ≤ midKblk L D q k Δ θ * τ s := fun s _ =>
    Drel_haarCE_le_edgeSum_small p p' α hq hL hD hΔ hgap hn hpk (hpd (s + 1)) (htrs (s + 1))
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef ((isCondExp_haarCE p p' α).posDef (hpd 0)) (htrs 0)
    (by rw [(isCondExp_haarCE p p' α).trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (p + p') ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  exact midCor45_small hq hk hL hD hθ hθ2 hΔ hK0 le_rfl midPsweep_nonneg le_rfl hx0 hxI
    (le_of_midNord_le hq hk hL hD hθ hθ2 hΔ hN) hmono hblock hsweep

end Sweeps

/-! ## The forward entropy bound of `middleBrickwork_of_entropy` -/

section Forward

variable {L D q k : ℕ} {Δ θ : ℝ}

theorem midTmin_le_two_sq (hθ : 0 < θ) : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ

/-- **Forward bound, ordinary sector, large system.** For `2ℓ ≤ n` (`ℓ = midEll`), `p = 0 ∨ p' = 0`, `p + p' ≤ k`,
`PathGapGe q k Δ`, `Δ > 0` (paths of ALL lengths), a brick order `σ`, `s ≥ Nmid` and any prefix list `l`:
`EntropyLe (L^D) q p p' (l ++ brickwork L D (2Ds) σ) θ`. -/
theorem entropyLe_brickwork_ordinary (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s : ℕ}
    (hN : Nmid L D q k Δ θ ≤ s) (l : List (Edge (L ^ D))) :
    EntropyLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) θ := by
  intro α _ _ ρ hρ hpd
  rw [chanList_append]
  have h := Drel_brickState_le_large p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk hσ hN
    (posDef_chanList p p' α l hpd) (by rw [trace_chanList]; exact hρ.2)
  exact h.trans (midTmin_le_two_sq hθ)

/-- **Forward bound, small system** (`n < 2ℓ`, `ℓ = midEll`), every sector `p + p' ≤ k`: with `PathGapGe q k Δ`,
`Δ > 0` (paths of ALL lengths), a brick order `σ`, `s ≥ Nmid` and any prefix `l`,
`EntropyLe (L^D) q p p' (l ++ brickwork L D (2Ds) σ) θ`. -/
theorem entropyLe_brickwork_small (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : L ^ D < 2 * midEll L D q k θ) {p p' : ℕ}
    (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {s : ℕ}
    (hN : Nmid L D q k Δ θ ≤ s) (l : List (Edge (L ^ D))) :
    EntropyLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) θ := by
  intro α _ _ ρ hρ hpd
  rw [chanList_append]
  have h := Drel_brickState_le_small p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hpk hσ
    (le_trans midNord_le_Nmid hN)
    (posDef_chanList p p' α l hpd) (by rw [trace_chanList]; exact hρ.2)
  have ht := midTmin_pos (k := k) hθ
  exact h.trans (by linarith [midTmin_le_two_sq (k := k) hθ])

/-- The sector `(0, 0)` holds for every edge list (`D(ρ‖E ρ) ≤ 0` by the index bound). -/
theorem entropyLe_zero_sector (hq : 1 ≤ q) (l : List (Edge (L ^ D))) (θ : ℝ) :
    EntropyLe (L ^ D) q 0 0 l θ := by
  intro α _ _ ρ hρ hpd
  have h := Drel_haarCE_le_index 0 0 α hq (posDef_chanList 0 0 α l hpd) (by rw [trace_chanList]; exact hρ.2)
  simp only [add_zero, mul_zero, Nat.cast_zero, zero_mul] at h
  exact h.trans (by positivity)

end Forward

end StrongKDesign

end
