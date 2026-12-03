import StrongKDesign.Middle.PathBlockReg
import StrongKDesign.MiddleConst

/-!
# Entropy factorisation inside a path block (Eisert Lemma 4.3)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P4; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`), Lemma 4.3. A path block is an injective site map `s : Fin b ↪ Fin n`
(for the snake path: `snakeInterval`), with path edges `blockEdge s i = (s i, s (i + 1))`, `i < b − 1`. On the
`(p, p')` register `PReg n q p p' × α` (reference `α` included, so the statement is complete), `E_B = blockTwirl` is
the Haar twirl of the block and `E_i` the twirl over a Haar gate on `blockEdge s i`.

## Main results

* `hsGap_blockTwirl`: `PathGapGe q k Δ` gives, for `r = p + p' ≤ k`, the gap inequality
  `Δ ⟨X, X − E_B X⟩ ≤ Σ_i ⟨X, X − E_i X⟩` for every `X` on the `(p, p')` register: the slices of
  `PathBlockReg.lean` move the `n`-site register with its mixed twirls to the ordinary `r`-copy twirls of the path
  register (the mixed-to-ordinary transfer is the partial transpose of the conjugate copies).
* **`Drel_blockTwirl_le` (Lemma 4.3)**: for `2 ≤ b`, `1 ≤ r ≤ k`, `Δ > 0` and a density matrix `ρ ≻ 0`,
  `D(ρ‖E_B ρ) ≤ ((2 ln 4 + 4 b r ln q)/Δ + 4/(b − 1)) Σ_i D(ρ‖E_i ρ)`.
* `blockCoef_le`, `Drel_blockTwirl_le_Kblk`: for `b ≤ 4ℓ` the coefficient is at most `(32 k ℓ ln q + 8)/Δ + 4`
  (`Drel_blockTwirl_le_midKblk`: `midKblk L D q k Δ θ` of `MiddleConstStatement.lean` at `ℓ = midEll L D q k θ`).
* `snakeInterval`, `blockEdge_snakeInterval`, `Drel_snakeBlock_le_Kblk`: the same for an interval `[a, a + b)` of
  the snake path, whose block edges are the snake edges `snakeEdge L D (a + i)`.

`Δ` is a lower bound on the path gap for paths of ALL lengths `b ≥ 2`, short paths included.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (sliceMap sum_trace_sliceMap sliceMap_mint ptSwap ptSwap_kron_conj blk blk_kron_one_conj copySplit copySplit_apply submatrix_conj groupTwirl groupTwirl_apply twirlDim IsCondExp isCondExp_groupTwirl hsGap_of_slices groupTwirl_of_inRepCommutant inRepCommutant_groupTwirl Drel Drel_groupTwirl_le_of_gap Drel_nonneg posDef_groupTwirl trace_groupTwirl)

variable {n b q : ℕ}

section Block

variable (s : Fin b ↪ Fin n) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The path gap on a block of the `(p, p')` register.** From `PathGapGe q k Δ` and `1 ≤ p + p' ≤ k`:
`Δ ⟨X, X − E_B X⟩ ≤ Σ_{i < b − 1} ⟨X, X − E_i X⟩` for every `X`, `⟨X, Y⟩ = re tr(X† Y)`. -/
theorem hsGap_blockTwirl {k : ℕ} {Δ : ℝ} (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p') (hrk : p + p' ≤ k)
    (hb : 2 ≤ b) (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Δ * (Xᴴ * (X - blockTwirl s p p' α X)).trace.re ≤
      ∑ i, (Xᴴ * (X - groupTwirl (haar (Fin q × Fin q)) (π i) X)).trace.re :=
  hsGap_of_slices (fun w => sliceMap (sliceEquiv s p p' α q) w) (fun X Y => sum_trace_sliceMap _ X Y)
    (E := fun i X => groupTwirl (haar (Fin q × Fin q)) (π i) X) (F := fun X => blockTwirl s p p' α X)
    (E' := fun i Y => edgeTwirlR q (p + p') (pathEdge b i) Y) (F' := fun Y => globalTwirlR q (p + p') b Y)
    (fun w i X => sliceMap_groupTwirl_edge s p p' α w i (π i) (hπ i) X)
    (fun w X => sliceMap_blockTwirl s p p' α w X) (fun Y => hgap (p + p') hr hrk b hb Y) X

/-- The block twirl absorbs the twirl of each block edge: `E_i ∘ E_B = E_B`. -/
theorem groupTwirl_blockTwirl (i : Fin (b - 1))
    (π : UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ)
    (hπ : ∀ u, (π u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    groupTwirl (haar (Fin q × Fin q)) π (blockTwirl s p p' α X) = blockTwirl s p p' α X := by
  refine groupTwirl_of_inRepCommutant _ fun u => ?_
  have hu : embedGate (pathEdge b i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈
      unitaryGroup (Reg b q) ℂ := Mixed.embedGate_mem_unitary u.2
  have h := inRepCommutant_groupTwirl (haar (Reg b q)) (blockRep s p p' α) X ⟨_, hu⟩
  rw [coe_blockRep, ← embedGate_mapEdge_eq] at h
  rw [hπ u]
  exact h

/-- **Eisert Lemma 4.3 (entropy factorisation inside a path block).** For a path block `s : Fin b ↪ Fin n` with
`b ≥ 2`, a sector with `1 ≤ r = p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0` (a lower bound on the gap of paths of
ALL lengths), and a density matrix `ρ ≻ 0` on the `(p, p')` register with reference `α`:
`D(ρ‖E_B ρ) ≤ ((2 ln 4 + 4 b r ln q)/Δ + 4/(b − 1)) Σ_{i < b − 1} D(ρ‖E_i ρ)`,
where `E_i` is the twirl over a Haar gate on the block edge `(s i, s (i + 1))`, given by any continuous
representation `π i` with the values `R(embedGate (blockEdge s i) u) ⊗ 1`. -/
theorem Drel_blockTwirl_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hrk : p + p' ≤ k) (hb : 2 ≤ b)
    (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) :
    Drel ρ (blockTwirl s p p' α ρ) ≤
      ((2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((b - 1 : ℕ) : ℝ)) *
        ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) := by
  have hM : 0 < b - 1 := by omega
  set C : ℝ := ((q : ℝ) ^ (b * (p + p'))) ^ 2 with hCdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hC : 1 ≤ C := one_le_pow₀ (one_le_pow₀ hq1)
  have hCD : (twirlDim (blockRep (q := q) s p p' α) : ℝ) ≤ C := by
    have h := twirlDim_blockRep_le (q := q) s p p' α
    rw [hCdef]
    exact_mod_cast h
  have h := Drel_groupTwirl_le_of_gap (haar (Reg b q)) (blockRep s p p' α) hM
    (fun i => isCondExp_groupTwirl _ (π i)) (fun i X => groupTwirl_blockTwirl s p p' α i (π i) (hπ i) X) hΔ
    (hsGap_blockTwirl s p p' α hgap hr hrk hb π hπ) hC hCD hρ hρ1
  have hlog : 2 * Real.log (4 * C) = 2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q := by
    have hqpos : (0 : ℝ) < q := by linarith
    rw [Real.log_mul (by norm_num) (by positivity), hCdef, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hlog] at h
  exact h

/-- The coefficient of Lemma 4.3 for a block of at most `4ℓ` sites: at most `(32 k ℓ ln q + 8)/Δ + 4`. -/
theorem blockCoef_le (hq : 1 ≤ q) {k ℓ : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hrk : p + p' ≤ k) (hb : 2 ≤ b)
    (hbℓ : b ≤ 4 * ℓ) :
    (2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((b - 1 : ℕ) : ℝ) ≤
      (32 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 8) / Δ + 4 := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hm : ((b * (p + p') : ℕ) : ℝ) ≤ 4 * (ℓ : ℝ) * k := by
    have : b * (p + p') ≤ 4 * ℓ * k := Nat.mul_le_mul hbℓ hrk
    exact_mod_cast this
  have hnum : 2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q ≤
      32 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 8 := by
    have := mul_le_mul_of_nonneg_right hm hlogq
    have hk : 0 ≤ (k : ℝ) * ℓ * Real.log q := by positivity
    nlinarith
  have hb1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - 1 by omega)
  exact add_le_add (div_le_div_of_nonneg_right hnum hΔ.le) (div_le_self (by norm_num) hb1)

/-- **Lemma 4.3 with the explicit block coefficient**: for a block of `2 ≤ b ≤ 4ℓ` sites,
`D(ρ‖E_B ρ) ≤ ((32 k ℓ ln q + 8)/Δ + 4) Σ_i D(ρ‖E_i ρ)`. -/
theorem Drel_blockTwirl_le_Kblk (hq : 1 ≤ q) {k ℓ : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hrk : p + p' ≤ k) (hb : 2 ≤ b) (hbℓ : b ≤ 4 * ℓ)
    (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) :
    Drel ρ (blockTwirl s p p' α ρ) ≤
      ((32 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 8) / Δ + 4) *
        ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) := by
  have hsum : 0 ≤ ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) :=
    Finset.sum_nonneg fun i _ => Drel_nonneg hρ.posSemidef (posDef_groupTwirl _ _ hρ) hρ1
      (by rw [trace_groupTwirl]; exact hρ1)
  exact (Drel_blockTwirl_le s p p' α hq hΔ hgap hr hrk hb π hπ hρ hρ1).trans
    (mul_le_mul_of_nonneg_right (blockCoef_le p p' hq hΔ hrk hb hbℓ) hsum)

/-- **Lemma 4.3 with the coefficient `midKblk` of `MiddleConstStatement.lean`**, for a block of `2 ≤ b ≤ 4ℓ` sites,
`ℓ = midEll L D q k θ`. -/
theorem Drel_blockTwirl_le_midKblk (hq : 1 ≤ q) {L D k : ℕ} {Δ θ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hrk : p + p' ≤ k) (hb : 2 ≤ b) (hbℓ : b ≤ 4 * midEll L D q k θ)
    (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate (blockEdge s i) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) :
    Drel ρ (blockTwirl s p p' α ρ) ≤
      midKblk L D q k Δ θ * ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) :=
  Drel_blockTwirl_le_Kblk s p p' α hq hΔ hgap hr hrk hb hbℓ π hπ hρ hρ1

end Block

/-! ## Blocks of the snake path -/

section Snake

/-- The positions `[a, a + b)` of the snake path, as a block `Fin b ↪ Fin (L ^ D)`. -/
def snakeInterval (L D a b : ℕ) (h : a + b ≤ L ^ D) : Fin b ↪ Fin (L ^ D) :=
  ⟨fun j => snake L D ⟨a + j, by omega⟩, fun j j' hjj => by
    have := congrArg Fin.val ((snake L D).injective hjj)
    exact Fin.ext (by simpa using this)⟩

/-- The block edges of a snake interval are the snake edges. -/
theorem blockEdge_snakeInterval {L D a b : ℕ} (h : a + b ≤ L ^ D) (i : Fin (b - 1)) :
    blockEdge (snakeInterval L D a b h) i = snakeEdge L D (a + i) (by have := i.2; omega) :=
  Subtype.ext rfl

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Lemma 4.3 on the snake path.** For the block of the positions `[a, a + b)` of the snake,
`2 ≤ b ≤ 4ℓ`, `1 ≤ p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0` (paths of all lengths) and a density matrix `ρ ≻ 0`:
`D(ρ‖E_B ρ) ≤ ((32 k ℓ ln q + 8)/Δ + 4) Σ_{i < b − 1} D(ρ‖E_{a+i} ρ)`, where `E_{a+i}` is the twirl over a Haar gate
on the snake edge `snakeEdge L D (a + i)`. -/
theorem Drel_snakeBlock_le_Kblk {L D a b k ℓ : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hrk : p + p' ≤ k) (hab : a + b ≤ L ^ D) (hb : 2 ≤ b) (hbℓ : b ≤ 4 * ℓ)
    (π : Fin (b - 1) → (UG (Fin q × Fin q) →ₜ* unitaryGroup (PReg (L ^ D) q p p' × α) ℂ))
    (hπ : ∀ i u, (π i u : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) =
      parRep p p' (embedGate (snakeEdge L D (a + i) (by have := i.2; omega))
        (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef)
    (hρ1 : ρ.trace.re = 1) :
    Drel ρ (blockTwirl (snakeInterval L D a b hab) p p' α ρ) ≤
      ((32 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 8) / Δ + 4) *
        ∑ i, Drel ρ (groupTwirl (haar (Fin q × Fin q)) (π i) ρ) :=
  Drel_blockTwirl_le_Kblk (snakeInterval L D a b hab) p p' α hq hΔ hgap hr hrk hb hbℓ π
    (fun i u => by rw [hπ i u, blockEdge_snakeInterval]) hρ hρ1

end Snake

end StrongKDesign

end
