import StrongKDesign.Tools.BellDefect.LocalCompare
import StrongKDesign.Tools.BellDefect.Detect
import StrongKDesign.Tools.BellDefect.BlockGlue
import StrongKDesign.Tools.BellDefect.DefectStep

/-!
# One-state inequalities for a weighted family of blocks

Fix a finite family of blocks `i : ι` with weights `w i ≥ 0`, site sets `A i` and connected edge sets `Γ i ⊆ E(G)`
(`ConnOn (Γ i) (A i)`). For one state `σ` of the sector `(r + 1, r' + 1)` (positive definite, trace one) this file
sums the per-block estimates of `LocalCompare.lean` (T2, T3), `Detect.lean` (Lemma 7) and `BlockGlue.lean` over the
family. These are the static hypotheses of the counting theorem (`Notes/13_12_single_log_middle_any_graph.tex`).

## Main definitions

* `lem7C q r r' b = 24 (r+1)(r'+1) (10 + 52/5 · 2 K₀ b log q)`: the coefficient of Lemma 7 on at most `b` sites.

## Main results

* `lcF_nonneg`, `lcE_mono`, `lem7C_nonneg`, `lem7C_mono`;
* `sum_edgeFinset_edgeDE` (S0): `Σ_{z ∈ E(G)} edgeDE z = E · gAvgW (reW G)`;
* `static_blocks` (S1): `Σ_i w_i D(σ‖F_{A_i} σ) ≤ ℓ₀ lcE(a_max) · E · gAvgW + lem7C(a_max) Σ_i w_i h_{A_i}(σ)`;
* `sum_edgeDF_le_blocks` (S2): the edge terms `edgeDF` over `E(G)` against the blocks of an injective edge map;
* `haarCE_le_family` (S3): `D(σ‖E σ) ≤ γ · 3M · Σ_i w_i D(σ‖F_{A_i} σ)` from the interval blocks;
* `haarCE_le_family_mix` (S3, mixture form): the same when the interval orders `v p` are drawn with weights `π p`
  (`Σ π = 1`) and the interval `s` of order `p` sits in the block `ψ (p, s)` of weight `π p`;
* `sum_bellH_le_bellHq` (S4): `Σ_i w_i h_{A_i} ≤ q^{-a_min} Σ_i w_i H_{A_i}`;
* `Drel_latIndepCE_le_good` (S5): T3 with the edge terms restricted to `E(G)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## Constants -/

/-- The coefficient of Lemma 7 for blocks of at most `b` sites. -/
def lem7C (q r r' b : ℕ) : ℝ :=
  24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (10 + 52 / 5 * (2 * bellK0 r r' * b * Real.log q))

theorem bellK0_nonneg (r r' : ℕ) : 0 ≤ bellK0 r r' := by
  unfold bellK0
  positivity

theorem lem7C_mono {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) {a b : ℕ} (hab : a ≤ b) :
    lem7C q r r' a ≤ lem7C q r r' b := by
  unfold lem7C
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2K : 0 ≤ 2 * bellK0 r r' := mul_nonneg (by norm_num) (bellK0_nonneg r r')
  have h1 : 2 * bellK0 r r' * a * Real.log q ≤ 2 * bellK0 r r' * b * Real.log q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab' h2K) hlog
  have h0 : (0 : ℝ) ≤ 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem lem7C_nonneg {q : ℕ} (hq : 1 ≤ q) (r r' b : ℕ) : 0 ≤ lem7C q r r' b := by
  refine le_trans ?_ (lem7C_mono hq r r' (Nat.zero_le b))
  unfold lem7C
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  positivity

theorem lcE_mono {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {a b : ℕ} (hab : a ≤ b) :
    lcE q k Δ a ≤ lcE q k Δ b := by
  unfold lcE
  have hK : 0 ≤ 2 * arbK4 q k Δ := by linarith [arbK4_ge_four (k := k) hq hΔ]
  refine mul_le_mul_of_nonneg_left ?_ hK
  unfold lcC
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h1 : 4 * (a : ℝ) * k * Real.log q ≤ 4 * (b : ℝ) * k * Real.log q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hlog
  have h2 : 2 * Real.log 4 + 4 * (a : ℝ) * k * Real.log q ≤ 2 * Real.log 4 + 4 * (b : ℝ) * k * Real.log q := by
    linarith
  have := div_le_div_of_nonneg_right h2 hΔ.le
  linarith

theorem lcF_nonneg {q : ℕ} (hq : 1 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 ≤ lcF q k Δ :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (lcE_nonneg hq k hΔ _)

/-- A sum over an injective reindexing of nonnegative terms is at most the full sum. -/
theorem sum_comp_le_of_injective {κ ι : Type*} [Fintype κ] [Fintype ι] {φ : κ → ι}
    (hφ : Function.Injective φ) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ z, g (φ z) ≤ ∑ i, g i := by
  have h := Finset.sum_map Finset.univ ⟨φ, hφ⟩ g
  calc ∑ z, g (φ z) = ∑ x ∈ Finset.univ.map ⟨φ, hφ⟩, g x := h.symm
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

/-! ## S0: the edge terms of `G` -/

/-- **S0**: `Σ_{z ∈ E(G)} D(ρ‖E_z ρ) = E · gAvgW (reW G) ρ`. -/
theorem sum_edgeFinset_edgeDE {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p p' : ℕ)
    (α : Type*) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ z ∈ G.edgeFinset, edgeDE p p' α ρ z = (reE G : ℝ) * gAvgW p p' α (reW G) ρ := by
  rw [← sum_gEdges_Drel_eq G p p' α ρ]
  symm
  refine Finset.sum_bij (fun e _ => s(e.1.1, e.1.2)) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_gEdges] at he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact he.2
  · intro e₁ h₁ e₂ h₂ h
    rw [mem_gEdges] at h₁ h₂
    rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · exfalso
      have h3 : e₂.1.2 < e₂.1.1 := by rw [← ha, ← hb]; exact h₁.1
      exact lt_asymm h₂.1 h3
  · intro z hz
    induction z using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
      rcases lt_or_gt_of_ne (G.ne_of_adj hz) with h | h
      · exact ⟨⟨(u, v), G.ne_of_adj hz⟩, mem_gEdges.2 ⟨h, hz⟩, rfl⟩
      · exact ⟨⟨(v, u), (G.ne_of_adj hz).symm⟩, mem_gEdges.2 ⟨h, hz.symm⟩, Sym2.eq_swap⟩
  · intro e _
    exact (edgeDE_edgeSym p p' α ρ e).symm

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## S1: the static estimate -/

/-- Lemma 7 and T2 on one block of `amin ≤ |A| ≤ amax` sites. -/
theorem Drel_latIndepCE_block_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) (hne : Γ.Nonempty) {amin amax : ℕ} (hmin : amin ≤ A.card) (hmax : A.card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z + lem7C q r r' amax * bellH α R A σ := by
  have hq1 : 1 ≤ q := by omega
  have hdA : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card := hd.trans (Nat.pow_le_pow_right (by omega) hmin)
  have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq1 hdA hR hσ htr
  have hT2 := Drel_regionCE_le_connOn (r + 1) (r' + 1) α hq1 hΔ hgap (by omega) hpk hconn hne hσ htr
  have hsum : 0 ≤ ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  have hE : lcE q k Δ A.card * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    mul_le_mul_of_nonneg_right (lcE_mono hq1 k hΔ hmax) hsum
  have hH : 0 ≤ bellH α R A σ := bellH_nonneg hq1 (by linarith) A hσ
  have hc : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) =
      lem7C q r r' A.card := by
    unfold lem7C bellK0
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hB : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) *
      bellH α R A σ ≤ lem7C q r r' amax * bellH α R A σ := by
    rw [hc]
    exact mul_le_mul_of_nonneg_right (lem7C_mono hq1 r r' hmax) hH
  linarith

/-- **S1, the static estimate**: Lemma 7 and T2 on every block, summed with the multiplicity bound `ℓ₀`. -/
theorem static_blocks {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ} (hmin : ∀ i, amin ≤ (A i).card)
    (hmax : ∀ i, (A i).card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ}
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      ell0 * lcE q k Δ amax * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
  have hq1 : 1 ≤ q := by omega
  have hf0 : ∀ z, 0 ≤ edgeDE (r + 1) (r' + 1) α σ z := fun z => edgeDE_nonneg _ _ α hσ htr z
  have hL : 0 ≤ lcE q k Δ amax := lcE_nonneg hq1 k hΔ amax
  have h1 : ∀ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      lcE q k Δ amax * ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α R (A i) σ) := by
    intro i
    have hb := Drel_latIndepCE_block_le hq hΔ hgap hpk hR (hconn i) (hne i) (hmin i) (hmax i) hd hσ htr
    have hfil : G.edgeFinset.filter (fun z => z ∈ Γ i) = Γ i := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩
    have hΓ : ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z =
        w i * ∑ z ∈ Γ i, edgeDE (r + 1) (r' + 1) α σ z := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hfil, Finset.mul_sum]
    rw [hΓ]
    calc _ ≤ w i * (lcE q k Δ amax * ∑ z ∈ Γ i, edgeDE (r + 1) (r' + 1) α σ z +
          lem7C q r r' amax * bellH α R (A i) σ) := mul_le_mul_of_nonneg_left hb (hw i)
      _ = _ := by ring
  have hx : ∑ i, ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z =
      ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  have hm : ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z ≤
      ∑ z ∈ G.edgeFinset, ell0 * edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hmult z) (hf0 z)
  have hS0 := sum_edgeFinset_edgeDE G (r + 1) (r' + 1) α σ
  rw [← Finset.mul_sum] at hm
  calc _ ≤ ∑ i, (lcE q k Δ amax *
          ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α R (A i) σ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = lcE q k Δ amax *
          ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx]
    _ ≤ lcE q k Δ amax * (ell0 * ∑ z ∈ G.edgeFinset, edgeDE (r + 1) (r' + 1) α σ z) +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
      have := mul_le_mul_of_nonneg_left hm hL
      linarith
    _ = _ := by rw [hS0]; ring

/-! ## S2: the edge terms against the blocks -/

/-- **S2**: if every edge `z` of `G` lies in the block `φ z` (`φ` injective, weight `ω`), the edge terms `edgeDF`
are bounded by the weighted block terms. -/
theorem sum_edgeDF_le_blocks {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 1 ≤ q) (φ : {z // z ∈ G.edgeFinset} → ι)
    (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω) (hwφ : ∀ z, w (φ z) = ω)
    (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z)) (hw : ∀ i, 0 ≤ w i) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ z : Sym2 (Fin n), (if z ∈ G.edgeSet then edgeDF (r + 1) (r' + 1) α σ z else 0) ≤
      (1 / ω) * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have h1 : ∑ z : Sym2 (Fin n), (if z ∈ G.edgeSet then edgeDF (r + 1) (r' + 1) α σ z else 0) =
      ∑ z : {z // z ∈ G.edgeFinset}, edgeDF (r + 1) (r' + 1) α σ z.1 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun z => by simp [SimpleGraph.mem_edgeFinset]) _
  rw [h1, Finset.mul_sum]
  calc _ ≤ ∑ z : {z // z ∈ G.edgeFinset},
        1 / ω * (w (φ z) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (φ z)) σ)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hwφ z, ← mul_assoc, one_div_mul_cancel hω.ne', one_mul]
        exact Drel_latIndepCE_mono (r + 1) (r' + 1) α hq (fun x hx => hmem z x (Sym2.mem_toFinset.1 hx)) hσ htr
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_comp_le_of_injective hφ hg0) (by positivity)

/-! ## S3: the global twirl against the family -/

/-- **S3**: the gluing inequality `Drel_haarCE_le_blocks`, with the interval `s` inside the block `ψ s` of weight
one (`ψ` injective). -/
theorem haarCE_le_family {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ s, w (ψ s) = 1)
    (hsubψ : ∀ s : Fin (ivN n M), pathSitesV v (ivLo M s) (ivHi n M s) ⊆ A (ψ s)) (hw : ∀ i, 0 ≤ w i)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      pfGamma * (3 * M) * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have h := Drel_haarCE_le_blocks hq hpk v hM hn hσ htr
  rw [Finset.sum_range] at h
  have hK : 0 ≤ pfGamma * (3 * (M : ℝ)) := mul_nonneg (Real.exp_pos _).le (by positivity)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc _ ≤ ∑ s : Fin (ivN n M), w (ψ s) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ s)) σ) :=
        Finset.sum_le_sum fun s _ => by
          rw [hwψ s, one_mul]
          exact Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ s) hσ htr
    _ ≤ _ := sum_comp_le_of_injective hψ hg0

/-- **S3, mixture form**: the interval orders `v p` are drawn with weights `π p`; the block of the interval `s` of
order `p` is `ψ (p, s)`, of weight `π p` (`ψ` injective). -/
theorem haarCE_le_family_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (hπ1 : ∑ p, π p = 1) (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    (hw : ∀ i, 0 ≤ w i) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      pfGamma * (3 * M) * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have hK : 0 ≤ pfGamma * (3 * (M : ℝ)) := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hp : ∀ p, Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤ pfGamma * (3 * M) *
      ∑ s : Fin (ivN n M), Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ) := by
    intro p
    have h := Drel_haarCE_le_blocks hq hpk (v p) hM hn hσ htr
    rw [Finset.sum_range] at h
    exact h
  set D := Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) with hD
  have hDmix : D = ∑ p, π p * D := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hstep : ∀ p, π p * D ≤ pfGamma * (3 * M) *
      ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) := by
    intro p
    calc π p * D ≤ π p * (pfGamma * (3 * M) * ∑ s : Fin (ivN n M),
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ)) :=
          mul_le_mul_of_nonneg_left (hp p) (hπ0 p)
      _ = pfGamma * (3 * M) * ∑ s : Fin (ivN n M), π p *
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hK
          rw [hwψ p s]
          exact mul_le_mul_of_nonneg_left
            (Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ p s) hσ htr) (hπ0 p)
  calc D = ∑ p, π p * D := hDmix
    _ ≤ ∑ p, pfGamma * (3 * M) *
        ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) :=
        Finset.sum_le_sum fun p _ => hstep p
    _ = pfGamma * (3 * M) * ∑ x : P × Fin (ivN n M),
        w (ψ x) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ x)) σ) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_comp_le_of_injective hψ hg0) hK

/-! ## S4: the Bell weight against `H` -/

/-- **S4**: `h_A ≤ H_A / q^{|A|} ≤ H_A / q^{a_min}`, summed with weights. -/
theorem sum_bellH_le_bellHq {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hw : ∀ i, 0 ≤ w i)
    {amin : ℕ} (hmin : ∀ i, amin ≤ (A i).card) {β : ℕ → ℝ} (hβ : ∀ a, 0 ≤ β a) (hq : 1 ≤ q) {R : ℝ}
    (hR : 0 ≤ R) {σ : LatM} (hσ : σ.PosDef) :
    ∑ i, w i * bellH α R (A i) σ ≤ (1 / (q : ℝ) ^ amin) * ∑ i, w i * bellHq α R β (A i) σ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hpa : (q : ℝ) ^ amin ≤ (q : ℝ) ^ (A i).card := pow_le_pow_right₀ (by exact_mod_cast hq) (hmin i)
  have hpos : 0 < (q : ℝ) ^ amin := pow_pos hq0 _
  have hH := bellH_nonneg hq hR (A i) hσ
  have hG := mul_nonneg (hβ (A i).card) (bellG_nonneg hq (A i) σ)
  rw [bellHq_eq]
  have h1 : bellH α R (A i) σ ≤ 1 / (q : ℝ) ^ amin *
      ((q : ℝ) ^ (A i).card * (bellH α R (A i) σ + β (A i).card * bellG α (A i) σ)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hpos]
    have h2 := mul_le_mul_of_nonneg_left hpa hH
    have h3 : 0 ≤ (q : ℝ) ^ (A i).card * (β (A i).card * bellG α (A i) σ) :=
      mul_nonneg (pow_nonneg hq0.le _) hG
    linarith
  calc _ ≤ w i * (1 / (q : ℝ) ^ amin *
        ((q : ℝ) ^ (A i).card * (bellH α R (A i) σ + β (A i).card * bellG α (A i) σ))) :=
        mul_le_mul_of_nonneg_left h1 (hw i)
    _ = _ := by ring

/-! ## S5: T3 restricted to the edges of `G` -/

/-- **S5**: T3 on a connected edge set `Γ₁ ⊆ E(G)`, with the edge terms written over `E(G)`. -/
theorem Drel_latIndepCE_le_good (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) {Γ₁ : Finset (Sym2 (Fin n))} {U S : Finset (Fin n)}
    (hsub : (↑Γ₁ : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hU : ConnOn Γ₁ U) (hΓ : Γ₁.Nonempty) (hS : S ⊆ U)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α S σ) ≤
      lcF q k Δ * ∑ z ∈ Γ₁, (if z ∈ G.edgeSet then edgeDF (r + 1) (r' + 1) α σ z else 0) := by
  refine (Drel_latIndepCE_le_connOn (r + 1) (r' + 1) α hq hΔ hgap (by omega) (by omega) hpk hU hΓ hS hσ
    htr).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun z hz => by simp [hsub hz]

end StrongKDesign

end
