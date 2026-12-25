import Designs.Graphs.VirtualPath
import RqcLean.Matrix.HilbertSchmidt.ConditionalExpectation
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Step1EntropyGrows.GateSequence

/-!
# Lemma 4.3 along a virtual order, and the comparison of virtual pairs with gates

Brief `Notes/plans/ARB_BRIEF.md`, track T2. For a virtual order `v : Fin n ≃ Fin n` of the sites
(`Designs/Graphs/VirtualPath.lean`), the intervals of positions of `v` are path blocks whose block edges are the virtual
pairs `vEdge v j`, which need not be gates. Lemma 4.3 (`Drel_blockTwirl_le`) applies to them unchanged. A virtual pair
is compared with the gates of a window through a tree path of 2–4 sites joining its ends (`VPath`):
`D(ρ‖E_{uw} ρ) ≤ D(ρ‖E_π ρ) ≤ K4 Σ_{e∈π} D(ρ‖E_e ρ)`.

## Main results

* `blockEdge_vInterval`, `mem_pathSitesV_iff_exists`, `regionCE_pathSitesV_eq_blockTwirl`: the region twirl over
  the positions `[a, c)` of `v` is the block twirl of `vInterval v a (c − a)`, whose block edges are virtual pairs.
* `vEdgeDrel`, `vEdgeSum` (`Σ_{j < n − 1} D(ρ‖E_{vEdge v j} ρ)`), `vEdgeSum_eq_sum_range`, `vEdgeSum_nonneg`.
* `Drel_blockTwirl_vInterval_le`: Lemma 4.3 on an interval of `v` of at most `3ℓ` sites, every sector.
* `blockCoef_le_arbK4`, **`Drel_gateCE_le_seg`**: a pair of sites of a path block of 2–4 sites is compared with the
  edges of the block, with coefficient `arbK4`.
* `hsF_gateCE_le_seg`: the same comparison for the Hilbert–Schmidt form `hsF`, for blocks of `b ≥ 2` sites.
* **`sum_Drel_vEdge_le`**: for a virtual path `VP` of the window `B`,
  `vEdgeSum VP.v ρ ≤ 2 arbK4 Σ_{m < |B|} D(ρ‖E_{B_m} ρ)` (congestion 2).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Intervals of a virtual order -/

section VBridge

/-- The block edges of an interval of `v` are the virtual pairs. -/
theorem blockEdge_vInterval (v : Fin n ≃ Fin n) {a b : ℕ} (h : a + b ≤ n) (i : Fin (b - 1)) :
    blockEdge (vInterval v a b h) i = vEdge v (a + i) (by have := i.2; omega) :=
  Subtype.ext rfl

/-- The sites at the positions `[a, c)` of `v` are the image of the interval of length `c − a`. -/
theorem mem_pathSitesV_iff_exists (v : Fin n ≃ Fin n) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ n) (k : Fin n) :
    k ∈ pathSitesV v a c ↔ ∃ j, vInterval v a (c - a) (by omega) j = k := by
  rw [mem_pathSitesV_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(v.symm k).1 - a, by omega⟩, ?_⟩
    show v ⟨a + ((v.symm k).1 - a), _⟩ = k
    have e : (⟨a + ((v.symm k).1 - a), by omega⟩ : Fin n) = v.symm k := Fin.ext (by simp only; omega)
    rw [e, Equiv.apply_symm_apply]
  · rintro ⟨j, rfl⟩
    show a ≤ (v.symm (v ⟨a + j, _⟩)).1 ∧ (v.symm (v ⟨a + j, _⟩)).1 < c
    rw [Equiv.symm_apply_apply]
    have := j.2
    simp only
    omega

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The region twirl over the positions `[a, c)` of `v` is the block twirl of the interval. -/
theorem regionCE_pathSitesV_eq_blockTwirl (v : Fin n ≃ Fin n) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ n) :
    regionCE (q := q) p p' α (pathSitesV v a c) = blockTwirl (vInterval v a (c - a) (by omega)) p p' α :=
  regionCE_eq_blockTwirl _ (mem_pathSitesV_iff_exists v hac hc) p p' α

/-- The relative entropy to the gate twirl of the virtual pair `j` (zero when `j + 1 ≥ n`). -/
def vEdgeDrel (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (j : ℕ) : ℝ :=
  if h : j + 1 < n then Rqc.Drel ρ (gateCE p p' α (vEdge v j h) ρ) else 0

theorem vEdgeDrel_nonneg (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (j : ℕ) : 0 ≤ vEdgeDrel p p' α v ρ j := by
  unfold vEdgeDrel
  split_ifs with h
  · have hE := isCondExp_gateCE (q := q) p p' α (vEdge v j h)
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  · exact le_rfl

/-- The sum over the virtual pairs `Σ_{j < n − 1} D(ρ‖E_{vEdge v j} ρ)`. -/
def vEdgeSum (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  ∑ j : Fin (n - 1), Rqc.Drel ρ (gateCE p p' α (vEdge v j (by have := j.2; omega)) ρ)

theorem vEdgeSum_eq_sum_range (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    vEdgeSum p p' α v ρ = ∑ j ∈ Finset.range (n - 1), vEdgeDrel p p' α v ρ j := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vEdgeDrel, dite_eq_left (by have := j.2; omega)]

theorem vEdgeSum_nonneg (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) : 0 ≤ vEdgeSum p p' α v ρ := by
  rw [vEdgeSum_eq_sum_range]
  exact Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j

/-- **Eisert Lemma 4.3 on an interval of a virtual order, every sector.** For `2 ≤ b ≤ 3ℓ`, `p + p' ≤ k`,
`PathGapGe q k Δ` with `Δ > 0`: `D(ρ‖E_B ρ) ≤ ((12 k ℓ log q + 3)/Δ + 4) Σ_{a ≤ j < a + b − 1} D(ρ‖E_{vEdge v j} ρ)`.
The sector `p + p' = 0` follows from the index bound. -/
theorem Drel_blockTwirl_vInterval_le (v : Fin n ≃ Fin n) {k : ℕ} (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k) {a b ℓ : ℕ} (hab : a + b ≤ n) (hb : 2 ≤ b) (hbℓ : b ≤ 3 * ℓ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (blockTwirl (vInterval v a b hab) p p' α ρ) ≤
      ((12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4) *
        ∑ j ∈ Finset.Ico a (a + b - 1), vEdgeDrel p p' α v ρ j := by
  have hsum : ∑ j ∈ Finset.Ico a (a + b - 1), vEdgeDrel p p' α v ρ j =
      ∑ i : Fin (b - 1), Rqc.Drel ρ (gateCE p p' α (vEdge v (a + i) (by have := i.2; omega)) ρ) := by
    rw [Finset.sum_Ico_eq_sum_range, show a + b - 1 - a = b - 1 by omega, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vEdgeDrel, dite_eq_left (by have := i.2; omega)]
  rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
  · have h1 := Drel_blockTwirl_le_index (vInterval v a b hab) p p' α hq hρ htr
    rw [h0, mul_zero, Nat.cast_zero, mul_zero, zero_mul] at h1
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have hK : 0 ≤ (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4 := by positivity
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico a (a + b - 1)) =>
      vEdgeDrel_nonneg p p' α v hρ htr j
    exact h1.trans (mul_nonneg hK h2)
  · rw [hsum]
    exact Drel_blockTwirl_le_Kblk (vInterval v a b hab) p p' α hq hΔ hgap hr hpk hb hbℓ
      (fun i => (parRepA p p' α).comp (gateRep (vEdge v (a + i) (by have := i.2; omega))))
      (fun i u => by rw [blockEdge_vInterval]; rfl) hρ htr

end VBridge

/-! ## Comparing a pair of sites with a short path -/

section Compare

variable {k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The coefficient of Lemma 4.3 on a path of at most 4 sites is at most `arbK4`. -/
theorem blockCoef_le_arbK4 (hq : 1 ≤ q) {b : ℕ} (hΔ : 0 < Δ) (hpk : p + p' ≤ k) (hb : 2 ≤ b) (hb4 : b ≤ 4) :
    (2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((b - 1 : ℕ) : ℝ) ≤ arbK4 q k Δ := by
  unfold arbK4
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hm : ((b * (p + p') : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    have : b * (p + p') ≤ 4 * k := Nat.mul_le_mul hb4 hpk
    exact_mod_cast this
  have hnum : 2 * Real.log 4 + 4 * ((b * (p + p') : ℕ) : ℝ) * Real.log q ≤
      2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by
    have := mul_le_mul_of_nonneg_right hm hlogq
    nlinarith
  have hb1 : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - 1 by omega)
  exact add_le_add (div_le_div_of_nonneg_right hnum hΔ.le) (div_le_self (by norm_num) hb1)

/-- **Comparison of a pair of sites with a short path.** If both ends of the edge `e` are sites of a path block
`s` of `2 ≤ b ≤ 4` sites, then `D(ρ‖E_e ρ) ≤ D(ρ‖E_s ρ) ≤ arbK4 Σ_{i < b − 1} D(ρ‖E_{blockEdge s i} ρ)` (first step:
the chain rule with `E_e E_s = E_s`; second step: Lemma 4.3). -/
theorem Drel_gateCE_le_seg (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    {b : ℕ} (s : Fin b ↪ Fin n) (hb : 2 ≤ b) (hb4 : b ≤ 4) (e : Edge n)
    (h₁ : e.1.1 ∈ Set.range s) (h₂ : e.1.2 ∈ Set.range s)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (gateCE p p' α e ρ) ≤
      arbK4 q k Δ * ∑ i : Fin (b - 1), Rqc.Drel ρ (gateCE p p' α (blockEdge s i) ρ) := by
  set R : Finset (Fin n) := Finset.univ.map s with hRdef
  have hR : ∀ x, x ∈ R ↔ ∃ j, s j = x := fun x => by simp [hRdef]
  have hm₁ : e.1.1 ∈ R := (hR _).2 h₁
  have hm₂ : e.1.2 ∈ R := (hR _).2 h₂
  have hE := isCondExp_gateCE (q := q) p p' α e
  have hF := isCondExp_regionCE (q := q) p p' α (B := R)
  -- first step: `D(ρ‖E_e ρ) ≤ D(ρ‖E_R ρ)`
  have hstep : Rqc.Drel ρ (gateCE p p' α e ρ) ≤ Rqc.Drel ρ (regionCE p p' α R ρ) := by
    have hc := hE.Drel_chain' ρ (regionCE p p' α R ρ)
    rw [gateCE_regionCE p p' α e hm₁ hm₂] at hc
    have hnn : 0 ≤ Rqc.Drel (gateCE p p' α e ρ) (regionCE p p' α R ρ) :=
      Rqc.Drel_nonneg (hE.posDef hρ).posSemidef (hF.posDef hρ) (by rw [hE.trace]; exact htr)
        (by rw [hF.trace]; exact htr)
    linarith
  refine hstep.trans ?_
  rw [regionCE_eq_blockTwirl s hR p p' α]
  have hsum : 0 ≤ ∑ i : Fin (b - 1), Rqc.Drel ρ (gateCE p p' α (blockEdge s i) ρ) :=
    Finset.sum_nonneg fun i _ => by
      have hG := isCondExp_gateCE (q := q) p p' α (blockEdge s i)
      exact Rqc.Drel_nonneg hρ.posSemidef (hG.posDef hρ) htr (by rw [hG.trace]; exact htr)
  rcases Nat.eq_zero_or_pos (p + p') with h0 | hr
  · have h1 := Drel_blockTwirl_le_index s p p' α hq hρ htr
    rw [h0, mul_zero, Nat.cast_zero, mul_zero, zero_mul] at h1
    exact h1.trans (mul_nonneg (le_trans (by norm_num) (arbK4_ge_four hq hΔ)) hsum)
  · have h := Drel_blockTwirl_le s p p' α hq hΔ hgap hr hpk hb
      (fun i => (parRepA p p' α).comp (gateRep (blockEdge s i))) (fun i u => rfl) hρ htr
    exact h.trans (mul_le_mul_of_nonneg_right (blockCoef_le_arbK4 p p' hq hΔ hpk hb hb4) hsum)

/-- **The virtual pairs of a window against its gates (congestion 2).** For a virtual path `VP` of the window `B`:
`Σ_{j < n − 1} D(ρ‖E_{vEdge j} ρ) ≤ 2 arbK4 Σ_{m < |B|} D(ρ‖E_{B_m} ρ)`. -/
theorem sum_Drel_vEdge_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    {B : List (Edge n)} (VP : VPath B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    vEdgeSum p p' α VP.v ρ ≤
      2 * arbK4 q k Δ * ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ) := by
  have hf : ∀ m : ℕ, 0 ≤ Rqc.Drel ρ (gateSeq p p' α B m ρ) := fun m => by
    have hG := isCondExp_gateSeq (q := q) p p' α B m
    exact Rqc.Drel_nonneg hρ.posSemidef (hG.posDef hρ) htr (by rw [hG.trace]; exact htr)
  have hK : 0 ≤ arbK4 q k Δ := le_trans (by norm_num) (arbK4_ge_four hq hΔ)
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin (VP.len j - 1)),
      Rqc.Drel ρ (gateCE p p' α (blockEdge (VP.seg j) i) ρ) = Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
    intro j i
    have h := gateCE_eq_of_edgeSym_eq (q := q) p p' α (VP.gate_sym j i)
    simp only [List.get_eq_getElem] at h
    rw [gateSeq_of_lt p p' α (VP.gate j i).2, h]
  -- each virtual pair against the gates of its path
  have hj : ∀ j : Fin (n - 1),
      Rqc.Drel ρ (gateCE p p' α (vEdge VP.v j (by have := j.2; omega)) ρ) ≤
        arbK4 q k Δ * ∑ i : Fin (VP.len j - 1), Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
    intro j
    have h := Drel_gateCE_le_seg p p' α hq hΔ hgap hpk (VP.seg j) (VP.two_le_len j) (VP.len_le_four j)
      (vEdge VP.v j (by have := j.2; omega)) (VP.ends_mem j).1 (VP.ends_mem j).2 hρ htr
    rwa [Finset.sum_congr rfl fun i _ => hgate j i] at h
  -- double counting over the sigma type, fibred by the gate index
  have hcount : ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) ≤
      2 * ∑ m : Fin B.length, Rqc.Drel ρ (gateSeq p p' α B m ρ) := by
    rw [show ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) =
        ∑ x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)), Rqc.Drel ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ) from
      (Fintype.sum_sigma (fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        Rqc.Drel ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ))).symm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Σ j : Fin (n - 1), Fin (VP.len j - 1)))
      (fun x => VP.gate x.1 x.2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast VP.cong m) (hf m)
  calc vEdgeSum p p' α VP.v ρ
      ≤ ∑ j : Fin (n - 1), arbK4 q k Δ *
          ∑ i : Fin (VP.len j - 1), Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = arbK4 q k Δ *
          ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.Drel ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
        rw [Finset.mul_sum]
    _ ≤ arbK4 q k Δ * (2 * ∑ m : Fin B.length, Rqc.Drel ρ (gateSeq p p' α B m ρ)) :=
        mul_le_mul_of_nonneg_left hcount hK
    _ = 2 * arbK4 q k Δ * ∑ i ∈ Finset.range B.length, Rqc.Drel ρ (gateSeq p p' α B i ρ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Rqc.Drel ρ (gateSeq p p' α B i ρ))]
        ring

end Compare

/-! ## Hilbert–Schmidt form -/

section HilbertSchmidt

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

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

end HilbertSchmidt

end StrongKDesign
