import StrongKDesign.Tools.BellDefect.SubListing
import StrongKDesign.RandomEdge.SingleStatement
import StrongKDesign.Middle.ArbBlock
import StrongKDesign.Witness.IndepPath
import StrongKDesign.Graph.Cells.CellTwirl

/-!
# Local comparison on a connected edge set

For a connected set of edges `Γ` with vertex set `U` (`ConnOn Γ U`, `Notes/13_12_single_log_middle_any_graph.tex`),
the shared twirl `E_U = regionCE U` and the independent twirl `F_S = latIndepCE S` (`S ⊆ U`) are compared with the
twirls on the edges of `Γ`. The listing `SubVPath Γ U` (`SubListing.lean`) orders `U`; Lemma 4.3
(`Drel_blockTwirl_le`) bounds the twirl on an interval of the listing by its consecutive pairs, each pair is routed
through its path of 2–4 sites (`Drel_gateCE_le_seg`, factor `arbK4`), and every edge is used at most twice. For `F`
the intervals are glued by the averaged bisection `Drel_latIndepCE_prefix_le_pf`, so that the constant does not
depend on `|U|`.

## Main definitions

* `edgeDE p p' α ρ z = D(ρ‖E_e ρ)` for an orientation `e` of `z` (0 on a loop), `edgeDF p p' α ρ z = D(ρ‖F_z ρ)`;
* the constants `lcC q k Δ M = (2 log 4 + 4 M k log q)/Δ + 4`, `lcE q k Δ b = 2 arbK4 · lcC q k Δ b`,
  `lcF q k Δ = 2 e^{33/32} lcE q k Δ (32 pfW q k)` are defined in the Statement file
  `StrongKDesign/RandomEdge/SingleStatement.lean`;
* `segSum P f j`: the sum of `f` over the edges of the path of the pair `j` of the listing `P`.

## Main results

* `edgeDE_edgeSym`, `edgeDE_mk`, `edgeDE_nonneg`, `edgeDF_nonneg`;
* `Drel_latIndepCE_mono`: `S ⊆ T → D(ρ‖F_S ρ) ≤ D(ρ‖F_T ρ)`;
* `Drel_gateCE_le_regionCE`: `D(ρ‖E_e ρ) ≤ D(ρ‖E_B ρ)` for `e` inside `B`;
* `sum_segSum_le`: every edge is counted at most twice;
* **`Drel_regionCE_le_connOn`** (T2): `D(ρ‖E_U ρ) ≤ lcE q k Δ |U| · Σ_{z ∈ Γ} edgeDE z`;
* **`Drel_latIndepCE_le_connOn`** (T3): for `S ⊆ U`, `p, p' ≥ 1`,
  `D(ρ‖F_S ρ) ≤ lcF q k Δ · Σ_{z ∈ Γ} edgeDF z`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem lcC_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) : 0 ≤ lcC q k Δ M := by
  unfold lcC
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have : 0 ≤ 2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  have := div_nonneg this hΔ.le
  linarith

theorem lcE_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (b : ℕ) : 0 ≤ lcE q k Δ b :=
  mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four hq hΔ))) (lcC_nonneg hq k hΔ b)

/-- The coefficient of Lemma 4.3 on `2 ≤ m ≤ M` sites in a sector with `p + p' ≤ k` is at most `lcC q k Δ M`. -/
theorem blockCoef_le_lcC {q k : ℕ} {Δ : ℝ} (p p' : ℕ) (hq : 1 ≤ q) (hΔ : 0 < Δ) (hpk : p + p' ≤ k) {m M : ℕ}
    (hm : 2 ≤ m) (hmM : m ≤ M) :
    (2 * Real.log 4 + 4 * ((m * (p + p') : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ) ≤ lcC q k Δ M := by
  unfold lcC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hm' : ((m * (p + p') : ℕ) : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
    have : m * (p + p') ≤ M * k := Nat.mul_le_mul hmM hpk
    exact_mod_cast this
  have hnum : 2 * Real.log 4 + 4 * ((m * (p + p') : ℕ) : ℝ) * Real.log q ≤
      2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q := by
    have := mul_le_mul_of_nonneg_right hm' hlogq
    nlinarith
  have hb1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
  exact add_le_add (div_le_div_of_nonneg_right hnum hΔ.le) (div_le_self (by norm_num) hb1)

variable {n q k : ℕ} {Δ : ℝ}

/-! ## Sums over the paths of a listing -/

section SegSum

variable {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}

/-- The sum of `f` over the edges of the path of the consecutive pair `j` of the listing (0 if `j + 1 ≥ |U|`). -/
def segSum (P : SubVPath Γ U) (f : Sym2 (Fin n) → ℝ) (j : ℕ) : ℝ :=
  if h : j < U.card - 1 then ∑ i : Fin (P.len ⟨j, h⟩ - 1), f (edgeSym (blockEdge (P.seg ⟨j, h⟩) i)) else 0

theorem segSum_mono (P : SubVPath Γ U) {f g : Sym2 (Fin n) → ℝ} (h : ∀ z, f z ≤ g z) (j : ℕ) :
    segSum P f j ≤ segSum P g j := by
  unfold segSum
  split_ifs
  · exact Finset.sum_le_sum fun i _ => h _
  · exact le_rfl

theorem segSum_nonneg (P : SubVPath Γ U) {f : Sym2 (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z) (j : ℕ) :
    0 ≤ segSum P f j := by
  unfold segSum
  split_ifs
  · exact Finset.sum_nonneg fun i _ => hf _
  · exact le_rfl

/-- **Double counting**: every edge of `Γ` lies on at most two paths steps of the listing. -/
theorem sum_segSum_le (P : SubVPath Γ U) {f : Sym2 (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ j ∈ Finset.range (U.card - 1), segSum P f j ≤ 2 * ∑ z ∈ Γ, f z := by
  have h1 : ∑ j ∈ Finset.range (U.card - 1), segSum P f j =
      ∑ x : (Σ j : Fin (U.card - 1), Fin (P.len j - 1)), f (edgeSym (blockEdge (P.seg x.1) x.2)) := by
    rw [Finset.sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold segSum
    rw [dite_eq_left j.2]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Γ)
    (g := fun x : (Σ j : Fin (U.card - 1), Fin (P.len j - 1)) => edgeSym (blockEdge (P.seg x.1) x.2))
    (fun x _ => P.mem x.1 x.2), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.cong z) (hf z)

end SegSum

section LC

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## Edge terms -/

/-- `D(ρ‖E_e ρ)` for an orientation `e` of the pair `z` (0 if `z` is a loop). -/
def edgeDE (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (z : Sym2 (Fin n)) : ℝ :=
  if h : (Quot.out z).1 ≠ (Quot.out z).2 then Rqc.Drel ρ (gateCE p p' α ⟨Quot.out z, h⟩ ρ) else 0

/-- `D(ρ‖F_z ρ)`, the independent twirl on the sites of the pair `z`. -/
def edgeDF (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (z : Sym2 (Fin n)) : ℝ :=
  Rqc.Drel ρ (latIndepCE p p' α z.toFinset ρ)

theorem edgeDE_edgeSym (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (e : Edge n) :
    edgeDE p p' α ρ (edgeSym e) = Rqc.Drel ρ (gateCE p p' α e ρ) := by
  set w := Quot.out (edgeSym e) with hwdef
  have hw : s(w.1, w.2) = s(e.1.1, e.1.2) := Quot.out_eq (edgeSym e)
  have hne : w.1 ≠ w.2 := by
    intro h
    apply e.2
    rw [← Sym2.mk_isDiag_iff, ← hw, Sym2.mk_isDiag_iff]
    exact h
  unfold edgeDE
  rw [dite_eq_left hne, gateCE_eq_of_edgeSym_eq (q := q) p p' α (e := ⟨Quot.out (edgeSym e), hne⟩) (f := e) hw]

theorem edgeDE_mk (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {x y : Fin n} (h : x ≠ y) :
    edgeDE p p' α ρ s(x, y) = Rqc.Drel ρ (gateCE p p' α ⟨(x, y), h⟩ ρ) :=
  edgeDE_edgeSym p p' α ρ ⟨(x, y), h⟩

theorem edgeDE_nonneg {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) (z : Sym2 (Fin n)) : 0 ≤ edgeDE p p' α ρ z := by
  unfold edgeDE
  split_ifs with h
  · have hE := isCondExp_gateCE (q := q) p p' α ⟨Quot.out z, h⟩
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  · exact le_rfl

theorem edgeDF_nonneg {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) (z : Sym2 (Fin n)) : 0 ≤ edgeDF p p' α ρ z := by
  have hE := isCondExp_latIndepCE (q := q) p p' α z.toFinset
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-! ## Monotonicity -/

/-- **Monotonicity of the independent twirl**: `S ⊆ T → D(ρ‖F_S ρ) ≤ D(ρ‖F_T ρ)`. -/
theorem Drel_latIndepCE_mono (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α S ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α T ρ) := by
  have hS := isCondExp_latIndepCE (q := q) p p' α S
  have hT := isCondExp_latIndepCE (q := q) p p' α T
  have hc := hS.Drel_chain' ρ (latIndepCE p p' α T ρ)
  rw [latIndepCE_latIndepCE_of_subset p p' α hq h] at hc
  have hnn : 0 ≤ Rqc.Drel (latIndepCE p p' α S ρ) (latIndepCE p p' α T ρ) :=
    Rqc.Drel_nonneg (hS.posDef hρ).posSemidef (hT.posDef hρ) (by rw [hS.trace]; exact htr)
      (by rw [hT.trace]; exact htr)
  linarith

/-- `D(ρ‖E_e ρ) ≤ D(ρ‖E_B ρ)` when both ends of `e` lie in `B` (chain rule and `E_e E_B = E_B`). -/
theorem Drel_gateCE_le_regionCE (e : Edge n) {B : Finset (Fin n)} (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (gateCE p p' α e ρ) ≤ Rqc.Drel ρ (regionCE p p' α B ρ) := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  have hF := isCondExp_regionCE (q := q) p p' α B
  have hc := hE.Drel_chain' ρ (regionCE p p' α B ρ)
  rw [gateCE_regionCE p p' α e h₁ h₂] at hc
  have hnn : 0 ≤ Rqc.Drel (gateCE p p' α e ρ) (regionCE p p' α B ρ) :=
    Rqc.Drel_nonneg (hE.posDef hρ).posSemidef (hF.posDef hρ) (by rw [hE.trace]; exact htr)
      (by rw [hF.trace]; exact htr)
  linarith

/-! ## Intervals of a listing -/

/-- Lemma 4.3 on the positions `[a, c)` of an order `v`, with the coefficient `lcC q k Δ M` for `c − a ≤ M`. -/
theorem Drel_pathSitesV_le_lcC (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {a c M : ℕ} (hac : a + 2 ≤ c) (hc : c ≤ n) (hM : c - a ≤ M)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a c) ρ) ≤
      lcC q k Δ M * ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j := by
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (by omega) hc]
  have hsum : ∑ j ∈ Finset.Ico a (c - 1), vEdgeDrel p p' α v ρ j =
      ∑ i : Fin (c - a - 1), Rqc.Drel ρ (gateCE p p' α (vEdge v (a + i) (by have := i.2; omega)) ρ) := by
    rw [Finset.sum_Ico_eq_sum_range, show c - 1 - a = c - a - 1 by omega, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vEdgeDrel, dite_eq_left (by have := i.2; omega)]
  rw [hsum]
  have h := Drel_blockTwirl_le (vInterval v a (c - a) (by omega)) p p' α hq hΔ hgap hr hpk (by omega)
    (fun i => (parRepA p p' α).comp (gateRep (vEdge v (a + i) (by have := i.2; omega))))
    (fun i u => by rw [blockEdge_vInterval]; rfl) hρ htr
  have hs : 0 ≤ ∑ i : Fin (c - a - 1),
      Rqc.Drel ρ (gateCE p p' α (vEdge v (a + i) (by have := i.2; omega)) ρ) :=
    Finset.sum_nonneg fun i _ => by
      have hG := isCondExp_gateCE (q := q) p p' α (vEdge v (a + i) (by have := i.2; omega))
      exact Rqc.Drel_nonneg hρ.posSemidef (hG.posDef hρ) htr (by rw [hG.trace]; exact htr)
  exact h.trans (mul_le_mul_of_nonneg_right (blockCoef_le_lcC p p' hq hΔ hpk (by omega) hM) hs)

variable {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}

theorem card_le_of_finset (U : Finset (Fin n)) : U.card ≤ n := by
  simpa using Finset.card_le_univ U

/-- A consecutive pair of a listing against the edges of its path. -/
theorem vEdgeDrel_le_segSum (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    (P : SubVPath Γ U) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} {f : Sym2 (Fin n) → ℝ}
    (hf : ∀ e : Edge n, Rqc.Drel ρ (gateCE p p' α e ρ) ≤ f (edgeSym e)) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    {j : ℕ} (hj : j + 1 < U.card) :
    vEdgeDrel p p' α P.v ρ j ≤ arbK4 q k Δ * segSum P f j := by
  have hjn : j + 1 < n := lt_of_lt_of_le hj (card_le_of_finset U)
  have hjb : j < U.card - 1 := by omega
  have hK : 0 ≤ arbK4 q k Δ := le_trans (by norm_num) (arbK4_ge_four hq hΔ)
  unfold vEdgeDrel segSum
  rw [dite_eq_left hjn, dite_eq_left hjb]
  refine (Drel_gateCE_le_seg p p' α hq hΔ hgap hpk (P.seg ⟨j, hjb⟩) (P.two_le_len _) (P.len_le_four _)
    (vEdge P.v j hjn) (P.ends_mem ⟨j, hjb⟩ hjn).1 (P.ends_mem ⟨j, hjb⟩ hjn).2 hρ htr).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf _) hK

/-- The shared twirl on an interval `[a, c)` of a listing against the edges of the paths of its pairs. -/
theorem Drel_pathSitesV_segSum_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (P : SubVPath Γ U) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    {f : Sym2 (Fin n) → ℝ} (hf : ∀ e : Edge n, Rqc.Drel ρ (gateCE p p' α e ρ) ≤ f (edgeSym e))
    {a c M : ℕ} (hac : a + 2 ≤ c) (hc : c ≤ U.card) (hM : c - a ≤ M) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV P.v a c) ρ) ≤
      lcC q k Δ M * (arbK4 q k Δ * ∑ j ∈ Finset.Ico a (c - 1), segSum P f j) := by
  refine (Drel_pathSitesV_le_lcC p p' α hq hΔ hgap hr hpk P.v hac (hc.trans (card_le_of_finset U)) hM hρ
    htr).trans (mul_le_mul_of_nonneg_left ?_ (lcC_nonneg hq k hΔ M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  exact vEdgeDrel_le_segSum p p' α hq hΔ hgap hpk P hf hρ htr (by omega)

/-! ## T2: the shared twirl -/

/-- **Local comparison, shared twirl.** For a nonempty connected edge set `Γ` with vertex set `U`,
`1 ≤ p + p' ≤ k` and `PathGapGe q k Δ`: `D(ρ‖E_U ρ) ≤ lcE q k Δ |U| · Σ_{z ∈ Γ} D(ρ‖E_z ρ)`. -/
theorem Drel_regionCE_le_connOn (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α U ρ) ≤ lcE q k Δ U.card * ∑ z ∈ Γ, edgeDE p p' α ρ z := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have hf : ∀ e : Edge n, Rqc.Drel ρ (gateCE p p' α e ρ) ≤ edgeDE p p' α ρ (edgeSym e) :=
    fun e => (edgeDE_edgeSym p p' α ρ e).ge
  have h := Drel_pathSitesV_segSum_le p p' α hq hΔ hgap hr hpk P hf (a := 0) (c := U.card) (M := U.card)
    (by omega) le_rfl le_rfl hρ htr
  rw [P.sites, ← Finset.range_eq_Ico] at h
  have hd := sum_segSum_le P (edgeDE_nonneg p p' α hρ htr)
  have hK : 0 ≤ lcC q k Δ U.card * arbK4 q k Δ :=
    mul_nonneg (lcC_nonneg hq k hΔ _) (le_trans (by norm_num) (arbK4_ge_four hq hΔ))
  calc _ ≤ _ := h
    _ = (lcC q k Δ U.card * arbK4 q k Δ) * ∑ j ∈ Finset.range (U.card - 1), segSum P (edgeDE p p' α ρ) j := by
        ring
    _ ≤ (lcC q k Δ U.card * arbK4 q k Δ) * (2 * ∑ z ∈ Γ, edgeDE p p' α ρ z) :=
        mul_le_mul_of_nonneg_left hd hK
    _ = lcE q k Δ U.card * ∑ z ∈ Γ, edgeDE p p' α ρ z := by unfold lcE; ring

/-! ## T3: the independent twirl -/

/-- The forward twirl on an interval of a listing against the independent twirls on the edges. -/
theorem Drel_latFwdCE_pathSitesV_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p)
    (hpk : p ≤ k) (P : SubVPath Γ U) {a c M : ℕ} (hac : a + 2 ≤ c) (hc : c ≤ U.card) (hM : c - a ≤ M)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latFwdCE p p' α (pathSitesV P.v a c) ρ) ≤
      lcC q k Δ M * (arbK4 q k Δ * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j) := by
  have hρ1 : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have htr1 : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv]; exact htr
  rw [Drel_latFwdCE_eq p p' α _ hρ]
  let f1 : Sym2 (Fin n) → ℝ := fun z => Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
    (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) z.toFinset
      (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm))
  have hf : ∀ e : Edge n,
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (gateCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) e
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) ≤ f1 (edgeSym e) := fun e => by
    simp only [f1, edgeSym, Sym2.toFinset_mk_eq]
    exact Drel_gateCE_le_regionCE p 0 _ e (by simp) (by simp) hρ1 htr1
  refine (Drel_pathSitesV_segSum_le p 0 _ hq hΔ hgap (by omega) (by omega) P (f := f1) hf hac hc hM hρ1
    htr1).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    segSum_mono P (fun z => ?_) j) (le_trans (by norm_num) (arbK4_ge_four hq hΔ))) (lcC_nonneg hq k hΔ M)
  simp only [f1]
  rw [← Drel_latFwdCE_eq p p' α _ hρ]
  exact Drel_latFwdCE_le_latIndepCE _ hρ htr

/-- The conjugate twirl on an interval of a listing against the independent twirls on the edges. -/
theorem Drel_latConjCE_pathSitesV_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp' : 1 ≤ p')
    (hpk : p' ≤ k) (P : SubVPath Γ U) {a c M : ℕ} (hac : a + 2 ≤ c) (hc : c ≤ U.card) (hM : c - a ≤ M)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latConjCE p p' α (pathSitesV P.v a c) ρ) ≤
      lcC q k Δ M * (arbK4 q k Δ * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j) := by
  have hρ1 : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have htr1 : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv]; exact htr
  rw [Drel_latConjCE_eq p p' α _ hρ]
  let f1 : Sym2 (Fin n) → ℝ := fun z => Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
    (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) z.toFinset
      (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm))
  have hf : ∀ e : Edge n,
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (gateCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) e
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) ≤ f1 (edgeSym e) := fun e => by
    simp only [f1, edgeSym, Sym2.toFinset_mk_eq]
    exact Drel_gateCE_le_regionCE 0 p' _ e (by simp) (by simp) hρ1 htr1
  refine (Drel_pathSitesV_segSum_le 0 p' _ hq hΔ hgap (by omega) (by omega) P (f := f1) hf hac hc hM hρ1
    htr1).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    segSum_mono P (fun z => ?_) j) (le_trans (by norm_num) (arbK4_ge_four hq hΔ))) (lcC_nonneg hq k hΔ M)
  simp only [f1]
  rw [← Drel_latConjCE_eq p p' α _ hρ]
  exact Drel_latConjCE_le_latIndepCE _ hρ htr

/-- The leaf bound for the independent twirl on an interval of a listing. -/
theorem Drel_latIndepCE_pathSitesV_le (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p)
    (hp' : 1 ≤ p') (hpk : p + p' ≤ k) (P : SubVPath Γ U) {a c M : ℕ} (hac : a + 2 ≤ c) (hc : c ≤ U.card)
    (hM : c - a ≤ M) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α (pathSitesV P.v a c) ρ) ≤
      lcE q k Δ M * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j := by
  have hF := isCondExp_latFwdCE (q := q) p p' α (pathSitesV P.v a c)
  have hC := isCondExp_latConjCE (q := q) p p' α (pathSitesV P.v a c)
  have hsplit : Rqc.Drel ρ (latIndepCE p p' α (pathSitesV P.v a c) ρ) ≤
      Rqc.Drel ρ (latConjCE p p' α (pathSitesV P.v a c) ρ) +
        Rqc.Drel ρ (latFwdCE p p' α (pathSitesV P.v a c) ρ) := by
    rw [latIndepCE_apply]
    exact hC.Drel_map_le_add hρ (hF.posDef hρ)
  have h1 := Drel_latFwdCE_pathSitesV_le p p' α hq hΔ hgap hp (by omega) P hac hc hM hρ htr
  have h2 := Drel_latConjCE_pathSitesV_le p p' α hq hΔ hgap hp' (by omega) P hac hc hM hρ htr
  have he : lcE q k Δ M * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j =
      lcC q k Δ M * (arbK4 q k Δ * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j) +
        lcC q k Δ M * (arbK4 q k Δ * ∑ j ∈ Finset.Ico a (c - 1), segSum P (edgeDF p p' α ρ) j) := by
    unfold lcE; ring
  linarith

/-- **Local comparison, independent twirl, with a constant independent of the size of `U`.** For a nonempty
connected edge set `Γ` with vertex set `U`, `S ⊆ U`, `p, p' ≥ 1`, `p + p' ≤ k` and `PathGapGe q k Δ`:
`D(ρ‖F_S ρ) ≤ lcF q k Δ · Σ_{z ∈ Γ} D(ρ‖F_z ρ)`. -/
theorem Drel_latIndepCE_le_connOn (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p)
    (hp' : 1 ≤ p') (hpk : p + p' ≤ k) (hU : ConnOn Γ U) (hΓ : Γ.Nonempty) {S : Finset (Fin n)} (hS : S ⊆ U)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α S ρ) ≤ lcF q k Δ * ∑ z ∈ Γ, edgeDF p p' α ρ z := by
  have h2 := connOn_two_le_card hU hΓ
  obtain ⟨P⟩ := subVPath_exists hU h2
  have hq1 : 1 ≤ q := by omega
  refine (Drel_latIndepCE_mono p p' α hq1 hS hρ htr).trans ?_
  rw [← P.sites]
  have hd := segSum_nonneg P (edgeDF_nonneg p p' α hρ htr)
  have hpf := Drel_latIndepCE_prefix_le_pf p p' α hq hpk P.v h2 (card_le_of_finset U)
    (lcE_nonneg hq1 k hΔ (32 * pfW q k)) hd hρ htr
    (fun a c hac hc hM => Drel_latIndepCE_pathSitesV_le p p' α hq1 hΔ hgap hp hp' hpk P hac hc hM hρ htr)
  rw [← Finset.range_eq_Ico] at hpf
  have hsum := sum_segSum_le P (edgeDF_nonneg p p' α hρ htr)
  have hK : 0 ≤ lcE q k Δ (32 * pfW q k) * pfGamma :=
    mul_nonneg (lcE_nonneg hq1 k hΔ _) (Real.exp_pos _).le
  calc _ ≤ _ := hpf
    _ ≤ lcE q k Δ (32 * pfW q k) * pfGamma * (2 * ∑ z ∈ Γ, edgeDF p p' α ρ z) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = lcF q k Δ * ∑ z ∈ Γ, edgeDF p p' α ρ z := by unfold lcF; ring

end LC

end StrongKDesign
