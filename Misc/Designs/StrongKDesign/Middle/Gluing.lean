import Designs.KCopies.Step3RegionsToAll.TwoRegions
import RqcLean.Haar.Weingarten.GluingSpectator
import RqcLean.Entropy.Factorization.AdditiveGluing
import RqcLean.Channel.TwirlCommute
import Designs.KCopies.Averages.Region
import Designs.Graphs.Tiles
import Designs.Constants.Basic
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake

/-!
# Additive gluing along the snake, ordinary sectors (Eisert Lemma 4.4): superseded part

The part of `Designs/KCopies/Step3RegionsToAll/TwoRegions.lean` that the main line does not use.

## Main declarations

* **`Drel_haarCE_le_sum_blocks`** (Lemma 4.4, additive): on `n = L^D` sites cut along the snake into
  `m = n / ℓ` tiles (`1 ≤ ℓ`, `2ℓ ≤ n`), with blocks `i < m − 1` of two consecutive tiles, and `2 r² ≤ q^ℓ`:
  `D(ρ‖E ρ) ≤ Σ_{i < m−1} D(ρ‖E_{block i} ρ) + (m − 1) · 4 r² / q^ℓ` for every `ρ ≻ 0` of trace one;
* `Drel_haarCE_le_sum_blocks_midEll`: the same with `ℓ = midEll L D q k θ` and error `midTmin k θ / 16`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Path sites along the snake -/

section PathSites

variable {L D : ℕ}

theorem mem_pathSites_iff_symm {a b : ℕ} (s : Fin (L ^ D)) :
    s ∈ pathSites L D a b ↔ a ≤ ((snake L D).symm s).1 ∧ ((snake L D).symm s).1 < b := by
  have h := snake_mem_pathSites (L := L) (D := D) (a := a) (b := b) ((snake L D).symm s)
  rwa [Equiv.apply_symm_apply] at h

theorem pathSites_union_pathSites {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    pathSites L D a b ∪ pathSites L D b c = pathSites L D a c := by
  ext s
  simp only [Finset.mem_union, mem_pathSites_iff_symm]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem disjoint_pathSites_pathSites {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (pathSites L D a b) (pathSites L D c d) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  rw [mem_pathSites_iff_symm] at h1 h2
  omega

theorem pathSites_zero_full : pathSites L D 0 (L ^ D) = Finset.univ := by
  ext s
  simp only [Finset.mem_univ, iff_true, mem_pathSites_iff_symm]
  exact ⟨Nat.zero_le _, ((snake L D).symm s).2⟩

end PathSites

/-! ## Additive gluing along the snake (Eisert Lemma 4.4) -/

section Snake

variable {L D : ℕ}

/-- One gluing step along the snake: the union of the tiles `0, …, i` and the block `i` (tiles `i, i + 1`) glue to
the union of the tiles `0, …, i + 1`, with the error `exp (4 (p + p')² / q^ℓ)`. -/
theorem regionCE_block_glue_cpLe (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p p' : ℕ) (hs : p = 0 ∨ p' = 0)
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α] {i : ℕ} (hi : i + 1 < L ^ D / ℓ) :
    Rqc.CPLe (regionCE (q := q) p p' α (blockSites L D ℓ i) ∘ₗ
        regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (i + 1))))
      (((Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (i + 2)))) := by
  have m1 : tileStart (L ^ D) ℓ i ≤ tileStart (L ^ D) ℓ (i + 1) := tileStart_mono (by omega)
  have m2 : tileStart (L ^ D) ℓ (i + 1) ≤ tileStart (L ^ D) ℓ (i + 2) := tileStart_mono (by omega)
  have hB : ℓ ≤ (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1))).card := by
    rw [card_pathSites (tileStart_le _)]
    have := (tile_size (n := L ^ D) hℓ (show i < L ^ D / ℓ by omega)).1
    omega
  have hqB : q ^ ℓ ≤ q ^ (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1))).card :=
    Nat.pow_le_pow_right hq hB
  have hglue := regionCE_glue_cpLe hq p p' hs α (pathSites L D 0 (tileStart (L ^ D) ℓ i))
    (pathSites L D (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 1)))
    (pathSites L D (tileStart (L ^ D) ℓ (i + 1)) (tileStart (L ^ D) ℓ (i + 2)))
    (disjoint_pathSites_pathSites le_rfl) (disjoint_pathSites_pathSites m1) (disjoint_pathSites_pathSites le_rfl)
    (h2r.trans hqB)
  rw [pathSites_union_pathSites (Nat.zero_le _) m1, pathSites_union_pathSites m1 m2,
    pathSites_union_pathSites (Nat.zero_le _) m2] at hglue
  refine hglue.trans (Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) ?_)
  have hq0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
  have hqB' : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (pathSites L D (tileStart (L ^ D) ℓ i)
      (tileStart (L ^ D) ℓ (i + 1))).card := by exact_mod_cast hqB
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) hq0 hqB')

/-- **Additive gluing along the snake (Eisert Lemma 4.4, additive form), ordinary sectors.** On `n = L^D` sites cut
along the snake into `m = n / ℓ` tiles (`1 ≤ ℓ`, `2ℓ ≤ n`), with the blocks `i < m − 1` of two consecutive tiles
(`blockSites`), in a sector `(p, 0)` or `(0, p')` with `2 (p + p')² ≤ q^ℓ`, every `ρ ≻ 0` of trace one satisfies
`D(ρ‖E ρ) ≤ Σ_{i < m − 1} D(ρ‖E_{block i} ρ) + (m − 1) · 4 (p + p')² / q^ℓ`. -/
theorem Drel_haarCE_le_sum_blocks (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ L ^ D) (p p' : ℕ)
    (hs : p = 0 ∨ p' = 0) (h2r : 2 * (p + p') ^ 2 ≤ q ^ ℓ) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) +
        ((L ^ D / ℓ - 1 : ℕ) : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
  have hm2 : 2 ≤ L ^ D / ℓ := two_le_numTiles hℓ hn
  set M := L ^ D / ℓ - 1 with hM
  have hMm : L ^ D / ℓ = M + 1 := by omega
  set c : ℝ := Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) with hc
  let E : Fin M → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ :=
    fun j => regionCE p p' α (blockSites L D ℓ (Fin.rev j))
  let G : Fin (M + 1) → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ :=
    fun j => if j = Fin.last M then LinearMap.id
      else regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ (M + 1 - j)))
  have hstep : ∀ j : Fin M, Rqc.CPLe (E j ∘ₗ G j.succ) (((c : ℝ) : ℂ) • G j.castSucc) := by
    intro j
    have hj := j.2
    have hrev : (Fin.rev j : ℕ) = M - (j + 1) := Fin.val_rev j
    have hGc : G j.castSucc = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2))) := by
      simp only [G, (Fin.castSucc_lt_last j).ne, ↓reduceIte, Fin.val_castSucc]
      congr 3
      omega
    rw [hGc]
    by_cases hjM : (j : ℕ) + 1 = M
    · have hsucc : j.succ = Fin.last M := Fin.ext (by simp [hjM])
      have hr0 : (Fin.rev j : ℕ) = 0 := by omega
      have hE : E j = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2))) := by
        simp only [E, blockSites, hr0, zero_add, tileStart_zero hℓ hn]
      simp only [G, hsucc, ↓reduceIte, LinearMap.comp_id, hE]
      have h1 : (1 : ℝ) ≤ c := Real.one_le_exp (by positivity)
      have := Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl (haar _)
        ((parRepA p p' α).comp (regionRep (q := q) (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 2)))))) h1
      rwa [Complex.ofReal_one, one_smul] at this
    · have hsucc : j.succ ≠ Fin.last M := fun h => hjM (by simpa [Fin.ext_iff] using h)
      have hGs : G j.succ = regionCE p p' α (pathSites L D 0 (tileStart (L ^ D) ℓ ((Fin.rev j : ℕ) + 1))) := by
        simp only [G, hsucc, ↓reduceIte, Fin.val_succ]
        congr 3
        omega
      rw [hGs]
      exact regionCE_block_glue_cpLe hq hℓ p p' hs h2r α (i := (Fin.rev j : ℕ)) (by omega)
  have hlast : G (Fin.last M) = LinearMap.id := by simp [G]
  have key := Rqc.Drel_le_sum_add_sum_log_of_chain E (fun j => isCondExp_regionCE _ _ _ _)
    (fun j => Rqc.isCP_groupTwirl _ _) G (fun _ => c) (fun _ => Real.exp_pos _) hlast hstep hρ hρtr
  have hG0 : G 0 = haarCE p p' α := by
    have h0 : (0 : Fin (M + 1)) ≠ Fin.last M := by
      rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    simp only [G, h0, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
    rw [← hMm, tileStart_of_ge le_rfl, pathSites_zero_full, haarCE_eq_regionCE_univ]
  have hsum : ∑ j : Fin M, Rqc.Drel ρ (E j ρ) = ∑ i : Fin M, Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)
  have hlog : ∑ _j : Fin M, Real.log c = (M : ℝ) * (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
    rw [hc, Real.log_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hG0, hsum, hlog] at key
  exact key

end Snake

/-! ## The gluing error with the tile length `midEll` -/

section MidEll

variable {L D q k : ℕ} {θ : ℝ}

/-- **Additive gluing with the explicit tile length `ℓ = midEll L D q k θ`**, ordinary sectors `(p, 0)`, `(0, p')`
with `p + p' ≤ k`, on a large system (`2ℓ ≤ n = L^D`): for every `ρ ≻ 0` of trace one,
`D(ρ‖E ρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖E_{block i} ρ) + midTmin k θ / 16`. The error term is the `β` of `midCor45_large`
(which needs `β ≤ midTmin / 2`). -/
theorem Drel_haarCE_le_sum_blocks_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (regionCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) + midTmin k θ / 16 := by
  have h2 := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hpk' : ((p + p' : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
    nlinarith [(Nat.cast_nonneg (p + p') : (0 : ℝ) ≤ ((p + p' : ℕ) : ℝ))]
  have h2r : 2 * (p + p') ^ 2 ≤ q ^ midEll L D q k θ := by
    have : (2 * ((p + p' : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ midEll L D q k θ := by linarith
    exact_mod_cast this
  have hmain := Drel_haarCE_le_sum_blocks (by omega) (one_le_midEll hq hk hL hD hθ hθ2) hn p p' hs h2r α hρ hρtr
  have herr := gluingError_le_midTmin (D := D) hq hk hL hθ hpk
  linarith

end MidEll

end StrongKDesign
