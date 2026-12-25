import StrongKDesign.Middle.ArbBase
import StrongKDesign.Middle.IndepGlue

/-!
# Additive gluing along a virtual order (Eisert Lemma 4.4 for arbitrary `g`-sweeps)

Brief `Notes/plans/ARB_BRIEF.md`, track T5. The sites are ordered by an arbitrary `v : Fin n ≃ Fin n`, with intervals
`pathSitesV v a b`, tiles `[tileStart n ℓ i, tileStart n ℓ (i + 1))` and blocks `blockSitesV v ℓ i` (tiles `i` and
`i + 1`). One gluing step is `regionCE_glue_cpLe` (`Middle/Gluing.lean`), for the ordinary sectors. The independent
twirl is glued one family of copies at a time (`Middle/IndepGlue.lean`). The versions for the snake of the brickwork
are in `Misc/Designs/StrongKDesign/Middle/` (`Gluing.lean`, `IndepGlue.lean`).

## Gluing of the independent twirl

Write `F⁺`, `F⁻` for the forward and conjugate twirls of all sites, `F⁺_i`, `F⁻_i` for those on the block `B_i`,
`F = F⁻ F⁺` and `F_i = F⁻_i F⁺_i`. Then
* `D(ρ‖F⁻F⁺ρ) = D(ρ‖F⁻ρ) + D(F⁻ρ‖F⁺F⁻ρ)` (chain rule for the CE `F⁻`, and `F⁻F⁺ = F⁺F⁻`);
* `D(F⁻ρ‖F⁺F⁻ρ) ≤ Σ_i D(F⁻ρ‖F⁺_i F⁻ρ) + midTmin/16` (forward gluing applied to the state `F⁻ρ`), and
  `F⁻ρ = F⁻(F⁻_i ρ)` and `F⁺_i F⁻ρ = F⁻F⁺_i ρ = F⁻(F_i ρ)` (absorption `F⁻F⁻_i = F⁻`, commutation), so
  `D(F⁻ρ‖F⁺_i F⁻ρ) ≤ D(F⁻_i ρ‖F_i ρ)` (data processing under `F⁻`);
* `D(ρ‖F⁻ρ) ≤ Σ_i D(ρ‖F⁻_i ρ) + midTmin/16` (conjugate gluing);
* `D(ρ‖F⁻_i ρ) + D(F⁻_i ρ‖F_i ρ) = D(ρ‖F_i ρ)` (chain rule for the CE `F⁻_i`).

Adding the two block terms gives `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + midTmin/8`, with coefficient 1.

## Main results

* `pathSitesV_union_pathSitesV`, `disjoint_pathSitesV_pathSitesV`: interval algebra of `pathSitesV`;
* `regionCE_blockV_glue_cpLe`: one gluing step along `v`;
* **`Drel_haarCE_le_sum_blocksV`** (Lemma 4.4, additive, ordinary sectors): for `1 ≤ ℓ`, `2ℓ ≤ n` and
  `2 (p + p')² ≤ q^ℓ`, `D(ρ‖E ρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖E_{block i} ρ) + (n/ℓ − 1) · 4 (p + p')² / q^ℓ`;
* **`Drel_haarCE_le_sum_blocksV_arbEll`**: the same with `ℓ = arbEll n q k θ` and error `midTmin k θ / 16`;
* `Drel_latFwdCE_le_sum_blocksV`, `Drel_latConjCE_le_sum_blocksV`: gluing of the forward and conjugate twirls;
* **`Drel_latIndepCE_le_sum_blocksV`**: gluing of the independent twirl,
  `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_{B_i} ρ) + midTmin k θ / 8`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Interval algebra of `pathSitesV` -/

section PathSitesV

theorem pathSitesV_union_pathSitesV (v : Fin n ≃ Fin n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathSitesV v a b ∪ pathSitesV v b c = pathSitesV v a c := by
  ext s
  simp only [Finset.mem_union, mem_pathSitesV_iff]
  omega

theorem disjoint_pathSitesV_pathSitesV (v : Fin n ≃ Fin n) {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (pathSitesV v a b) (pathSitesV v c d) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  rw [mem_pathSitesV_iff] at h1 h2
  omega

end PathSitesV

/-! ## Additive gluing along `v` -/

section Glue

/-- One gluing step along `v`: the union of the tiles `0, …, i` and the block `i` (tiles `i, i + 1`) glue to the
union of the tiles `0, …, i + 1`, with the error `exp (4 (p + p')² / q^ℓ)`. -/
theorem regionCE_blockV_glue_cpLe (v : Fin n ≃ Fin n) (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p p' : ℕ)
    (hs : p = 0 ∨ p' = 0) (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α] {i : ℕ}
    (hi : i + 1 < n / ℓ) :
    Rqc.CPLe (regionCE (q := q) p p' α (blockSitesV v ℓ i) ∘ₗ
        regionCE p p' α (pathSitesV v 0 (tileStart n ℓ (i + 1))))
      (((Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        regionCE p p' α (pathSitesV v 0 (tileStart n ℓ (i + 2)))) := by
  have m1 : tileStart n ℓ i ≤ tileStart n ℓ (i + 1) := tileStart_mono (by omega)
  have m2 : tileStart n ℓ (i + 1) ≤ tileStart n ℓ (i + 2) := tileStart_mono (by omega)
  have hB : ℓ ≤ (pathSitesV v (tileStart n ℓ i) (tileStart n ℓ (i + 1))).card := by
    rw [card_pathSitesV v (tileStart_le _)]
    have := (tile_size (n := n) hℓ (show i < n / ℓ by omega)).1
    omega
  have hqB : q ^ ℓ ≤ q ^ (pathSitesV v (tileStart n ℓ i) (tileStart n ℓ (i + 1))).card :=
    Nat.pow_le_pow_right hq hB
  have hglue := regionCE_glue_cpLe hq p p' hs α (pathSitesV v 0 (tileStart n ℓ i))
    (pathSitesV v (tileStart n ℓ i) (tileStart n ℓ (i + 1)))
    (pathSitesV v (tileStart n ℓ (i + 1)) (tileStart n ℓ (i + 2)))
    (disjoint_pathSitesV_pathSitesV v le_rfl) (disjoint_pathSitesV_pathSitesV v m1)
    (disjoint_pathSitesV_pathSitesV v le_rfl) (h2r.trans hqB)
  rw [pathSitesV_union_pathSitesV v (Nat.zero_le _) m1, pathSitesV_union_pathSitesV v m1 m2,
    pathSitesV_union_pathSitesV v (Nat.zero_le _) m2] at hglue
  refine hglue.trans (Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) ?_)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
  have hqB' : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (pathSitesV v (tileStart n ℓ i) (tileStart n ℓ (i + 1))).card := by
    exact_mod_cast hqB
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) hq0 hqB')

/-- **Additive gluing along a virtual order (Eisert Lemma 4.4, additive form), ordinary sectors.** On `n` sites cut
along the order `v` into `m = n / ℓ` tiles (`1 ≤ ℓ`, `2ℓ ≤ n`), with the blocks `i < m − 1` of two consecutive
tiles (`blockSitesV`), in a sector `(p, 0)` or `(0, p')` with `2 (p + p')² ≤ q^ℓ`, every `ρ ≻ 0` of trace one
satisfies `D(ρ‖E ρ) ≤ Σ_{i < m − 1} D(ρ‖E_{block i} ρ) + (m − 1) · 4 (p + p')² / q^ℓ`. -/
theorem Drel_haarCE_le_sum_blocksV (v : Fin n ≃ Fin n) (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n)
    (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) +
        ((n / ℓ - 1 : ℕ) : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
  have hm2 : 2 ≤ n / ℓ := two_le_numTiles hℓ hn
  set M := n / ℓ - 1 with hM
  have hMm : n / ℓ = M + 1 := by omega
  set c : ℝ := Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) with hc
  let E : Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    fun j => regionCE p p' α (blockSitesV v ℓ (Fin.rev j))
  let G : Fin (M + 1) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    fun j => if j = Fin.last M then LinearMap.id
      else regionCE p p' α (pathSitesV v 0 (tileStart n ℓ (M + 1 - j)))
  have hstep : ∀ j : Fin M, Rqc.CPLe (E j ∘ₗ G j.succ) (((c : ℝ) : ℂ) • G j.castSucc) := by
    intro j
    have hj := j.2
    have hrev : (Fin.rev j : ℕ) = M - (j + 1) := Fin.val_rev j
    have hGc : G j.castSucc = regionCE p p' α (pathSitesV v 0 (tileStart n ℓ ((Fin.rev j : ℕ) + 2))) := by
      simp only [G, (Fin.castSucc_lt_last j).ne, ↓reduceIte, Fin.val_castSucc]
      congr 3
      omega
    rw [hGc]
    by_cases hjM : (j : ℕ) + 1 = M
    · have hsucc : j.succ = Fin.last M := Fin.ext (by simp [hjM])
      have hr0 : (Fin.rev j : ℕ) = 0 := by omega
      have hE : E j = regionCE p p' α (pathSitesV v 0 (tileStart n ℓ ((Fin.rev j : ℕ) + 2))) := by
        simp only [E, blockSitesV, hr0, zero_add, tileStart_zero hℓ hn]
      simp only [G, hsucc, ↓reduceIte, LinearMap.comp_id, hE]
      have h1 : (1 : ℝ) ≤ c := Real.one_le_exp (by positivity)
      have := Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl (haar _)
        ((parRepA p p' α).comp (regionRep (q := q) (pathSitesV v 0 (tileStart n ℓ ((Fin.rev j : ℕ) + 2)))))) h1
      rwa [Complex.ofReal_one, one_smul] at this
    · have hsucc : j.succ ≠ Fin.last M := fun h => hjM (by simpa [Fin.ext_iff] using h)
      have hGs : G j.succ = regionCE p p' α (pathSitesV v 0 (tileStart n ℓ ((Fin.rev j : ℕ) + 1))) := by
        simp only [G, hsucc, ↓reduceIte, Fin.val_succ]
        congr 3
        omega
      rw [hGs]
      exact regionCE_blockV_glue_cpLe v hq hℓ p p' hs h2r α (i := (Fin.rev j : ℕ)) (by omega)
  have hlast : G (Fin.last M) = LinearMap.id := by simp [G]
  have key := Rqc.Drel_le_sum_add_sum_log_of_chain E (fun j => isCondExp_regionCE _ _ _ _)
    (fun j => Rqc.isCP_groupTwirl _ _) G (fun _ => c) (fun _ => Real.exp_pos _) hlast hstep hρ hρtr
  have hG0 : G 0 = haarCE p p' α := by
    have h0 : (0 : Fin (M + 1)) ≠ Fin.last M := by
      rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    simp only [G, h0, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
    rw [← hMm, tileStart_of_ge le_rfl, pathSitesV_zero_full, haarCE_eq_regionCE_univ]
  have hsum : ∑ j : Fin M, Rqc.Drel ρ (E j ρ) =
      ∑ i : Fin M, Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)
  have hlog : ∑ _j : Fin M, Real.log c = (M : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
    rw [hc, Real.log_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hG0, hsum, hlog] at key
  exact key

end Glue

/-! ## The gluing error with the tile length `arbEll` -/

section ArbEll

variable {k : ℕ} {θ : ℝ}

/-- With `ℓ = arbEll n q k θ` and `r ≤ k`, the additive gluing error `(n/ℓ − 1) · 4 r² / q^ℓ` is at most
`midTmin k θ / 16` (`gluingError_le_midTmin` at `L = n`, `D = 1`). -/
theorem gluingError_le_midTmin_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) {r : ℕ} (hr : r ≤ k) :
    ((n / arbEll n q k θ - 1 : ℕ) : ℝ) * (4 * (r : ℝ) ^ 2 / (q : ℝ) ^ arbEll n q k θ) ≤ midTmin k θ / 16 := by
  have h := gluingError_le_midTmin (D := 1) hq hk hn2 hθ hr
  rwa [pow_one, ← arbEll_eq] at h

/-- **Additive gluing along `v` with the explicit tile length `ℓ = arbEll n q k θ`**, ordinary sectors `(p, 0)`,
`(0, p')` with `p + p' ≤ k`, on a large system (`2ℓ ≤ n`): for every `ρ ≻ 0` of trace one,
`D(ρ‖E ρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖E_{block i} ρ) + midTmin k θ / 16`. -/
theorem Drel_haarCE_le_sum_blocksV_arbEll (v : Fin n ≃ Fin n) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hn : 2 * arbEll n q k θ ≤ n) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (hpk : p + p' ≤ k) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ ∑ i : Fin (n / arbEll n q k θ - 1),
      Rqc.Drel ρ (regionCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 16 := by
  have h2 := two_mul_sq_le_pow_arbEll hq hk hn2 hθ hθ2
  have hpk' : ((p + p' : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
    nlinarith [(Nat.cast_nonneg (p + p') : (0 : ℝ) ≤ ((p + p' : ℕ) : ℝ))]
  have h2r : 2 * (p + p') ^ 2 ≤ q ^ arbEll n q k θ := by
    have : (2 * ((p + p' : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ arbEll n q k θ := by linarith
    exact_mod_cast this
  have hmain := Drel_haarCE_le_sum_blocksV v (by omega) (one_le_arbEll hq hk hn2 hθ hθ2) hn p p' hs h2r α hρ hρtr
  have herr := gluingError_le_midTmin_arb hq hk hn2 hθ hpk
  linarith

end ArbEll

/-! ## Gluing of the independent twirl along `v` -/

section Indep

variable {k : ℕ} {θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Ordinary gluing for the forward family along `v`** (conjugate copies in the reference): on a large system, for
`p ≤ k` and every `ρ ≻ 0` of trace one, `D(ρ‖F⁺ρ) ≤ Σ_i D(ρ‖F⁺_i ρ) + midTmin k θ / 16`. -/
theorem Drel_latFwdCE_le_sum_blocksV (v : Fin n ≃ Fin n) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * arbEll n q k θ ≤ n) (hp : p ≤ k)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latFwdCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (n / arbEll n q k θ - 1),
        Rqc.Drel ρ (latFwdCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 16 := by
  have hρ' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  have h := Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn p 0 (Or.inr rfl) (by omega)
    ((Fin p' → StrongDesign.Reg n q) × α) hρ' htr'
  rw [haarCE_eq_regionCE_univ] at h
  have hback : ∀ B : Finset (Fin n),
      (latFwdCE p p' α B ρ).submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm =
        regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm) := fun B => by
    rw [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  have hfwd : ∀ B : Finset (Fin n), latFwdCE p p' α B ρ =
      (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)).submatrix (fwdSplit p p' α)
          (fwdSplit p p' α) := fun B => rfl
  have hstep1 : Rqc.Drel ρ (latFwdCE p p' α Finset.univ ρ) ≤
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) Finset.univ
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) := by
    have := Drel_submatrix_le (fwdSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ Finset.univ).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hfwd] at this
  have hstep2 : ∀ i : Fin (n / arbEll n q k θ - 1),
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) (blockSitesV v (arbEll n q k θ) i)
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) ≤
        Rqc.Drel ρ (latFwdCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) := fun i => by
    rw [← hback]
    exact Drel_submatrix_le (fwdSplit p p' α).symm hρ ((isCondExp_latFwdCE p p' α _).posDef hρ)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep2 i]

/-- **Ordinary gluing for the conjugate family along `v`** (forward copies in the reference): on a large system,
for `p' ≤ k` and every `ρ ≻ 0` of trace one, `D(ρ‖F⁻ρ) ≤ Σ_i D(ρ‖F⁻_i ρ) + midTmin k θ / 16`. -/
theorem Drel_latConjCE_le_sum_blocksV (v : Fin n ≃ Fin n) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * arbEll n q k θ ≤ n) (hp' : p' ≤ k)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (n / arbEll n q k θ - 1),
        Rqc.Drel ρ (latConjCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 16 := by
  have hρ' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  have h := Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn 0 p' (Or.inl rfl) (by omega)
    ((Fin p → StrongDesign.Reg n q) × α) hρ' htr'
  rw [haarCE_eq_regionCE_univ] at h
  have hback : ∀ B : Finset (Fin n),
      (latConjCE p p' α B ρ).submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm =
        regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm) := fun B => by
    rw [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  have hconj : ∀ B : Finset (Fin n), latConjCE p p' α B ρ =
      (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)).submatrix (conjSplit p p' α)
          (conjSplit p p' α) := fun B => rfl
  have hstep1 : Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) ≤
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) Finset.univ
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) := by
    have := Drel_submatrix_le (conjSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ Finset.univ).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hconj] at this
  have hstep2 : ∀ i : Fin (n / arbEll n q k θ - 1),
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) (blockSitesV v (arbEll n q k θ) i)
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) ≤
        Rqc.Drel ρ (latConjCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) := fun i => by
    rw [← hback]
    exact Drel_submatrix_le (conjSplit p p' α).symm hρ ((isCondExp_latConjCE p p' α _).posDef hρ)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep2 i]

end Indep

section IndepGlue

variable {k : ℕ} {θ : ℝ}

/-- **Gluing of the independent twirl along `v`** (Eisert (5.17), first line, additive form): on a large system
(`2 arbEll ≤ n`), for `p + p' ≤ k` and every `ρ ≻ 0` of trace one,
`D(ρ‖Fρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖F_{B_i} ρ) + midTmin k θ / 8`, `ℓ = arbEll n q k θ`, `F = latIndepCE univ`,
`F_{B_i} = latIndepCE (blockSitesV v ℓ i)`. Proof: the two per-block terms combine to `D(ρ‖F_{B_i} ρ)` by absorption,
data processing under `F⁻` and the chain rule for `F⁻_{B_i}`. -/
theorem Drel_latIndepCE_le_sum_blocksV (v : Fin n ≃ Fin n) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n)
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hn : 2 * arbEll n q k θ ≤ n) {p p' : ℕ} (hpk : p + p' ≤ k)
    {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (n / arbEll n q k θ - 1),
        Rqc.Drel ρ (latIndepCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) + midTmin k θ / 8 := by
  have hG := isCondExp_latConjCE (n := n) (q := q) p p' α Finset.univ
  have hGρ : (latConjCE p p' α Finset.univ ρ).PosDef := hG.posDef hρ
  have hGtr : (latConjCE p p' α Finset.univ ρ).trace.re = 1 := by rw [hG.trace]; exact htr
  -- chain rule for `F⁻`
  have hA : Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) =
      Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) +
        Rqc.Drel (latConjCE p p' α Finset.univ ρ)
          (latFwdCE p p' α Finset.univ (latConjCE p p' α Finset.univ ρ)) := by
    rw [latFwdCE_latConjCE_comm]
    exact hG.Drel_chain' ρ (latFwdCE p p' α Finset.univ ρ)
  -- forward gluing on the state `F⁻ρ`
  have hB := Drel_latFwdCE_le_sum_blocksV p p' α v hq hk hn2 hθ hθ2 hn (by omega) hGρ hGtr
  -- conjugate gluing
  have hE := Drel_latConjCE_le_sum_blocksV p p' α v hq hk hn2 hθ hθ2 hn (by omega) hρ htr
  -- per block: `D(F⁻ρ‖F⁺_i F⁻ρ) + D(ρ‖F⁻_i ρ) ≤ D(ρ‖F_i ρ)`
  have hC : ∀ i : Fin (n / arbEll n q k θ - 1),
      Rqc.Drel (latConjCE p p' α Finset.univ ρ)
        (latFwdCE p p' α (blockSitesV v (arbEll n q k θ) i) (latConjCE p p' α Finset.univ ρ)) +
      Rqc.Drel ρ (latConjCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) ≤
        Rqc.Drel ρ (latIndepCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) := fun i => by
    set Bi := blockSitesV v (arbEll n q k θ) i
    have hGi := isCondExp_latConjCE (n := n) (q := q) p p' α Bi
    have hFi := isCondExp_latFwdCE (n := n) (q := q) p p' α Bi
    have h1 : Rqc.Drel (latConjCE p p' α Finset.univ ρ) (latFwdCE p p' α Bi (latConjCE p p' α Finset.univ ρ)) =
        Rqc.Drel (latConjCE p p' α Finset.univ (latConjCE p p' α Bi ρ))
          (latConjCE p p' α Finset.univ (latConjCE p p' α Bi (latFwdCE p p' α Bi ρ))) := by
      rw [latFwdCE_latConjCE_comm, latConjCE_univ_latConjCE, latConjCE_univ_latConjCE]
    have h2 := hG.Drel_le (hGi.posDef hρ) (hGi.posDef (hFi.posDef hρ))
    have h3 := hGi.Drel_chain' ρ (latFwdCE p p' α Bi ρ)
    have e : latIndepCE p p' α Bi ρ = latConjCE p p' α Bi (latFwdCE p p' α Bi ρ) := rfl
    rw [e, h3, h1]
    linarith
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hC i
  rw [Finset.sum_add_distrib] at s1
  rw [hA]
  linarith

end IndepGlue

end StrongKDesign

end
