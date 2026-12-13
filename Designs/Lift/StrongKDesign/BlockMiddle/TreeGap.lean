import StrongKDesign.BlockMiddle.HsSweepDefs
import StrongKDesign.Middle.VPathExists
import StrongKDesign.Middle.ArbBlock

/-!
# The tree comparison: gates of a window against the global twirl

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, package 3. On the `(p, p')` register `PReg n q p p' × α`, with
`hsF E X = re tr(Xᴴ (X − E X))` (`HsSweepDefs.lean`), the gates of a window `T` (a gate list whose graph is
connected) dominate the global twirl:

  `(Δ² / 2) hsF E X ≤ Σ_{m < |T|} hsF E_{T_m} X`,  `E = haarCE`,

for `1 ≤ p + p' ≤ k` and `PathGapGe q k Δ`, `Δ > 0`. Route (the Hilbert–Schmidt analogue of `ArbBlock.lean`): a virtual
path `VPath T` (`vPath_exists`) orders the sites; the path gap on the virtual order gives
`Δ hsF E X ≤ Σ_j hsF E_{v_j v_{j+1}} X`; each virtual pair is compared with the 2–4 site tree path joining it,
`Δ hsF E_{uw} X ≤ Δ hsF E_π X ≤ Σ_{e ∈ π} hsF E_e X` (`hsF_gateCE_le_seg`); every gate is used by at most two paths.

## Main results

* `hsF_gateCE_le_seg`: a pair of sites of a path block of `b ≥ 2` sites against the edges of the block;
* **`treeGap_haarCE`**: the tree comparison above.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **A pair of sites against a path block.** If both ends of `e` are sites of the path block `s` (`b ≥ 2`), then
`Δ hsF E_e X ≤ Σ_{i < b − 1} hsF E_{blockEdge s i} X` (first `hsF E_e ≤ hsF E_s` since `E_s E_e = E_s`, then the path
gap on the block, `hsGap_blockTwirl`, through `regionCE_eq_blockTwirl`). -/
theorem hsF_gateCE_le_seg {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) {b : ℕ} (s : Fin b ↪ Fin n) (hb : 2 ≤ b) (e : Edge n)
    (h₁ : e.1.1 ∈ Set.range s) (h₂ : e.1.2 ∈ Set.range s)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Δ * hsF (gateCE p p' α e) X ≤ ∑ i : Fin (b - 1), hsF (gateCE p p' α (blockEdge s i)) X := by
  set R : Finset (Fin n) := Finset.univ.map s with hRdef
  have hR : ∀ x, x ∈ R ↔ ∃ j, s j = x := fun x => by simp [hRdef]
  have hm₁ : e.1.1 ∈ R := (hR _).2 h₁
  have hm₂ : e.1.2 ∈ R := (hR _).2 h₂
  have hE := isCondExp_gateCE (q := q) p p' α e
  have hF := isCondExp_regionCE (q := q) p p' α (B := R)
  have hstep : hsF (gateCE p p' α e) X ≤ hsF (regionCE p p' α R) X :=
    hsF_le_of_comp hE hF (fun Y => regionCE_gateCE p p' α e hm₁ hm₂ Y) X
  have h := hsGap_blockTwirl s p p' α hgap hr hpk hb
    (fun i => (parRepA p p' α).comp (gateRep (blockEdge s i))) (fun i u => rfl) X
  rw [← regionCE_eq_blockTwirl s hR p p' α] at h
  exact (mul_le_mul_of_nonneg_left hstep hΔ.le).trans h

/-- **The tree comparison.** For a window `T` of `n ≥ 2` sites, `1 ≤ p + p' ≤ k`, `PathGapGe q k Δ`, `Δ > 0`:
`(Δ² / 2) hsF E X ≤ Σ_{m < |T|} hsF E_{T_m} X` with `E = haarCE`. -/
theorem treeGap_haarCE {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsWindow T)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Δ ^ 2 / 2 * hsF (haarCE p p' α) X ≤ ∑ m : Fin T.length, hsF (gateCE p p' α (T.get m)) X := by
  obtain ⟨VP⟩ := vPath_exists hn hT
  have hf : ∀ m : Fin T.length, 0 ≤ hsF (gateCE p p' α (T.get m)) X := fun m =>
    hsF_nonneg (isCondExp_gateCE (q := q) p p' α _) X
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin (VP.len j - 1)),
      hsF (gateCE p p' α (blockEdge (VP.seg j) i)) X = hsF (gateCE p p' α (T.get (VP.gate j i))) X := by
    intro j i
    have h := gateCE_eq_of_edgeSym_eq (q := q) p p' α (VP.gate_sym j i)
    simp only [List.get_eq_getElem] at h
    simp only [List.get_eq_getElem]
    rw [h]
  have hj : ∀ j : Fin (n - 1),
      Δ * hsF (gateCE p p' α (vEdge VP.v j (by have := j.2; omega))) X ≤
        ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (T.get (VP.gate j i))) X := by
    intro j
    have h := hsF_gateCE_le_seg p p' α hΔ hgap hr hpk (VP.seg j) (VP.two_le_len j)
      (vEdge VP.v j (by have := j.2; omega)) (VP.ends_mem j).1 (VP.ends_mem j).2 X
    rwa [Finset.sum_congr rfl fun i _ => hgate j i] at h
  have hcount : ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (T.get (VP.gate j i))) X ≤
      2 * ∑ m : Fin T.length, hsF (gateCE p p' α (T.get m)) X := by
    rw [show ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (T.get (VP.gate j i))) X =
        ∑ x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)), hsF (gateCE p p' α (T.get (VP.gate x.1 x.2))) X from
      (Fintype.sum_sigma (fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        hsF (gateCE p p' α (T.get (VP.gate x.1 x.2))) X)).symm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Σ j : Fin (n - 1), Fin (VP.len j - 1)))
      (fun x => VP.gate x.1 x.2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast VP.cong m) (hf m)
  -- the path gap on the virtual order
  have hn0 : 0 + n ≤ n := by omega
  have hpath := hsGap_blockTwirl (vInterval VP.v 0 n hn0) p p' α hgap hr hpk (by omega)
    (fun i => (parRepA p p' α).comp (gateRep (blockEdge (vInterval VP.v 0 n hn0) i))) (fun i u => rfl) X
  have hreg := regionCE_pathSitesV_eq_blockTwirl (q := q) p p' α VP.v (a := 0) (c := n) (by omega) le_rfl
  rw [pathSitesV_zero_full, ← haarCE_eq_regionCE_univ] at hreg
  have hreg2 : haarCE (q := q) p p' α = blockTwirl (vInterval VP.v 0 n hn0) p p' α := hreg
  rw [← hreg2] at hpath
  have hsum : Δ * hsF (haarCE p p' α) X ≤ ∑ j : Fin (n - 1),
      hsF (gateCE p p' α (vEdge VP.v j (by have := j.2; omega))) X := by
    refine hpath.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have := blockEdge_vInterval VP.v hn0 j
    simp only [Nat.zero_add] at this
    rw [this]
    rfl
  have h3 : Δ * (Δ * hsF (haarCE p p' α) X) ≤ 2 * ∑ m : Fin T.length, hsF (gateCE p p' α (T.get m)) X :=
    calc Δ * (Δ * hsF (haarCE p p' α) X)
        ≤ Δ * ∑ j : Fin (n - 1), hsF (gateCE p p' α (vEdge VP.v j (by have := j.2; omega))) X :=
          mul_le_mul_of_nonneg_left hsum hΔ.le
      _ = ∑ j : Fin (n - 1), Δ * hsF (gateCE p p' α (vEdge VP.v j (by have := j.2; omega))) X := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), hsF (gateCE p p' α (T.get (VP.gate j i))) X :=
          Finset.sum_le_sum fun j _ => hj j
      _ ≤ _ := hcount
  nlinarith [h3]

end StrongKDesign
