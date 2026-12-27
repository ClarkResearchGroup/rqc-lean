import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.KCopies.Step2GatesToRegion.OneSweep
import Designs.Graphs.TiledSweeps
import Designs.Graphs.PackingFamily
import Designs.Constants.PolynomialBounds

/-!
# Ordinary sectors of consecutive graph sweeps at rate `k log(2k)`

In the sectors `p = 0` or `p' = 0`, `1 ≤ p + p' ≤ k`, on a connected graph with `n ≥ 2 pfW q k` sites, after
`C k log(2k) log(2nk/t)` consecutive graph sweeps the state has `D(Φρ‖E Φρ) ≤ t`. No seed is needed.

The blocks are the intervals of length `O(log k)` along a virtual path of the graph. The overlapping-block chain costs a
factor `2` (`Drel_regionCE_univ_le_two_mul_blocks`) and the block costs are bounded by the entropy production of one
sweep (`sum_blocks_Drel_regionCE_le`).

## Main results

* `Drel_haarCE_sweep_le`: one sweep, `D(σ‖Eσ) ≤ 288 · locC q γ · g² · k · M · (S(σ) − S(ρ))`, `M = pfW q k`;
* **`secLe_ordinary_sweepSharp`**: the count of sweeps.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q k g p p' : ℕ} {γ : ℝ}

/-- **One sweep in an ordinary sector.** With `M = pfW q k` and `2 M ≤ n`, after a graph sweep `B` of a connected
graph, `D(σ‖Eσ) ≤ 288 · locC q γ · g² · k · M · (S(σ) − S(ρ))`, `σ = chanList B ρ`. -/
theorem Drel_haarCE_sweep_le (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hs : p = 0 ∨ p' = 0)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hn2 : 2 ≤ n) (hn : 2 * pfW q k ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {B : List (Edge n)} (hB : GraphWin G g B) {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (chanList p p' α B ρ) (haarCE p p' α (chanList p p' α B ρ)) ≤
      288 * locC q γ * (g : ℝ) ^ 2 * k * pfW q k *
        (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  classical
  have hq1 : 1 ≤ q := by omega
  set M := pfW q k with hMdef
  have hM5 : 5 ≤ M := le_max_left _ _
  have hM : 1 ≤ M := by omega
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  set σ := chanList p p' α B ρ with hσdef
  have hσ : σ.PosDef := posDef_chanList p p' α B hρ
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_chanList]; exact htr
  set U : ℕ → Finset (Fin n) := fun s => ivVerts VP (ivLo M s) (ivHi n M s) with hUdef
  set Γ : ℕ → Finset (Sym2 (Fin n)) := fun s => ivEdges VP (ivLo M s) (ivHi n M s) with hΓdef
  have hlo : ∀ s ∈ Finset.range (ivN n M), ivLo M s + 2 ≤ ivHi n M s ∧ ivHi n M s ≤ n ∧
      ivHi n M s - ivLo M s ≤ 3 * M := by
    intro s hs'
    rw [Finset.mem_range] at hs'
    have h1 := two_mul_le_ivHi_sub_ivLo hM hn hs'
    have h2 := ivHi_sub_ivLo_lt hM hn hs'
    exact ⟨by omega, ivHi_le hM hn hs', by omega⟩
  have hconnU : ∀ s ∈ Finset.range (ivN n M), ConnOn (Γ s) (U s) := fun s hs' =>
    connOn_ivEdges VP (hlo s hs').1 (hlo s hs').2.1
  have hΓne : ∀ s ∈ Finset.range (ivN n M), (Γ s).Nonempty := by
    intro s hs'
    have h1 := le_card_ivVerts VP (hlo s hs').1 (hlo s hs').2.1
    have h2 := (hlo s hs').1
    have h3 : (U s).Nonempty := Finset.card_pos.1 (by simp only [hUdef]; omega)
    obtain ⟨x, hx⟩ := h3
    obtain ⟨z, hz, -⟩ := ((hconnU s hs').2.1 x).1 hx
    exact ⟨z, hz⟩
  have hsub : ∀ s ∈ Finset.range (ivN n M), Γ s ⊆ G.edgeFinset := by
    intro s _ z hz
    rw [SimpleGraph.mem_edgeFinset]
    exact ivEdges_subset_edgeSet VP (Finset.mem_coe.2 hz)
  have hA : ∀ s ∈ Finset.range (ivN n M), (U s).card ≤ 9 * M := by
    intro s hs'
    have h1 := card_ivVerts_le VP (hlo s hs').1 (hlo s hs').2.1
    have h2 := (hlo s hs').2.2
    simp only [hUdef]
    omega
  have hov : ∀ z ∈ G.edgeFinset, ((Finset.range (ivN n M)).filter fun s => z ∈ Γ s).card ≤ 8 := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by simpa using hz
      obtain ⟨e, he⟩ : ∃ e : Edge n, edgeSym e = s(a, b) := ⟨⟨(a, b), hab.ne⟩, rfl⟩
      have h := card_blocks_mem_le_count VP (Finset.nodup_toList _) hM hn e
      rw [he] at h
      have hnd := List.nodup_iff_count_le_one.1 (Finset.nodup_toList (gEdges G))
      have h1 := hnd e
      have h2 := hnd (edgeSwap e)
      exact h.trans (by omega)
  have hchain := Drel_regionCE_univ_le_two_mul_blocks (p := p) (p' := p') (α := α) (q := q) (k := k) (hq := hq) (hs := hs)
    (hpk := hpk) (v := VP.v) (M := M) (hM := le_rfl) (hn := hn) (hρ := hσ) (htr := hσtr)
  rw [← haarCE_eq_regionCE_univ] at hchain
  have hblocks := sum_blocks_Drel_regionCE_le (p := p) (p' := p') (α := α) (s := Finset.range (ivN n M)) (Γ := Γ)
    (U := U) (A := 9 * M) (ν := 8) hq1 hγ hgap hr hpk hB hconnU hΓne hsub hA hov hρ htr
  rw [← hσdef] at hblocks
  have hmono : ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel σ (regionCE p p' α (pathSitesV VP.v (ivLo M s) (ivHi n M s)) σ) ≤
      ∑ s ∈ Finset.range (ivN n M), Rqc.Drel σ (regionCE p p' α (U s) σ) :=
    Finset.sum_le_sum fun s hs' => Drel_regionCE_mono_sharp hq1
      (pathSitesV_subset_ivVerts VP (hlo s hs').1 (hlo s hs').2.1) hσ hσtr
  refine hchain.trans ((mul_le_mul_of_nonneg_left (hmono.trans hblocks) (by norm_num)).trans (le_of_eq ?_))
  push_cast
  ring

/-- The constant of `secLe_ordinary_sweepSharp`. -/
def ordSweepsC (q g : ℕ) (γ : ℝ) : ℝ := (1 + 3456 * locC q γ * (g : ℝ) ^ 2) * (1 + Real.log q) + 1

/-- **Ordinary sectors of consecutive sweeps at rate `k log(2k)`.** Let `C = ordSweepsC q g γ`. For `k ≥ 2`,
`n ≥ max 2 (2 pfW q k)`, `0 < t ≤ 1` and every connected `G` with `PathGapGe q k γ`: from some
`N₀ ≤ C k log(2k) log(2nk/t)` on, any `N ≥ N₀` consecutive sweeps of `G`, after any prefix `l`, bring every sector
`p = 0` or `p' = 0`, `1 ≤ p + p' ≤ k`, to `D(Φρ‖E Φρ) ≤ t`. -/
theorem secLe_ordinary_sweepSharp (q g : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hg : 1 ≤ g) (hγ : 0 < γ) :
    24 ≤ ordSweepsC q g γ ∧ ∀ (k n : ℕ) (t : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < t → t ≤ 1 →
      G.Connected → PathGapGe q k γ → 2 * pfW q k ≤ n →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ ordSweepsC q g γ * k * Real.log (2 * k) * Real.log (2 * n * k / t) ∧
        ∀ N, N₀ ≤ N → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
          ∀ (l B : List (Edge n)), Tiled N (GraphSweep G g) B → SecLe n q p p' (l ++ B) t := by
  have hq1 : 1 ≤ q := by omega
  set c₀ : ℝ := 3456 * locC q γ * (g : ℝ) ^ 2 with hc₀
  have hc₀0 : 0 ≤ c₀ := by
    have := locC_nonneg hq1 γ
    positivity
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  unfold ordSweepsC
  rw [← hc₀]
  set D : ℝ := (1 + c₀) * (1 + Real.log q) + 1 with hD
  have hD24 : 24 ≤ D := by
    have h8 : 8 ≤ locC q γ := by
      have h : 0 ≤ 64 * (7 / 10 + 2 * Real.log q) / γ ^ 2 :=
        div_nonneg (by linarith only [hlq]) (sq_nonneg γ)
      unfold locC
      exact le_add_of_nonneg_left h
    have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
    have h1 : 24 ≤ c₀ := by
      have h := mul_le_mul h8 hg2 zero_le_one (by linarith only [h8])
      rw [hc₀]
      linarith only [h]
    have h2 : 1 + c₀ ≤ (1 + c₀) * (1 + Real.log q) :=
      le_mul_of_one_le_right (by linarith only [h1]) (by linarith only [hlq])
    linarith only [h1, h2, hD]
  refine ⟨hD24, ?_⟩
  intro k n t G hk hn2 ht ht1 hconn hgap hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set L := Real.log (2 * k) with hLdef
  set Λ := Real.log (2 * n * k / t) with hΛdef
  have hl2 := Real.log_two_gt_d9
  have hL1 : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * k)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have h8 : (8 : ℝ) ≤ 2 * n * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  have hΛ1 : 1 ≤ Λ := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h8
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hM := pfW_le_twelve_log hq hk
  set c : ℝ := 288 * locC q γ * (g : ℝ) ^ 2 * k * pfW q k with hcdef
  have hc0 : 0 ≤ c := by
    have := locC_nonneg hq1 γ
    positivity
  have hkL : 1 ≤ (k : ℝ) * L := by nlinarith
  have hcle : 1 + c ≤ (1 + c₀) * (k * L) := by
    have h1 : c ≤ c₀ * (k * L) := by
      have h2 : 0 ≤ 288 * locC q γ * (g : ℝ) ^ 2 * k := by
        have := locC_nonneg hq1 γ
        positivity
      refine (mul_le_mul_of_nonneg_left hM h2).trans (le_of_eq ?_)
      rw [hc₀]; ring
    nlinarith
  set X : ℝ := 2 * (k : ℝ) * (n : ℝ) * Real.log q with hXdef
  have hX : 0 < X := by positivity
  have hXt : Real.log (X / t) ≤ (1 + Real.log q) * Λ := by
    have e : X / t = 2 * n * k / t * Real.log q := by rw [hXdef]; ring
    rw [e, Real.log_mul (by positivity) hlq.ne', ← hΛdef]
    have h1 := Real.log_le_self hlq.le
    nlinarith
  set N₀ := ⌈(1 + c) * ((1 + Real.log q) * Λ)⌉₊ with hN₀
  refine ⟨N₀, ?_, ?_⟩
  · have h0 : 0 ≤ (1 + c) * ((1 + Real.log q) * Λ) := by positivity
    have h1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (1 + c) * ((1 + Real.log q) * Λ) ≤ (1 + c₀) * (k * L) * ((1 + Real.log q) * Λ) :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    have h3 : 1 ≤ (k : ℝ) * L * Λ := by nlinarith
    have h4 : (N₀ : ℝ) ≤ D * (k * L * Λ) := by
      refine h1.trans ?_
      have e : D * (k * L * Λ) = (1 + c₀) * (k * L) * ((1 + Real.log q) * Λ) + k * L * Λ := by
        rw [hD]; ring
      rw [e]
      exact add_le_add h2 h3
    exact h4.trans_eq (by ring)
  · intro N hN p p' hs hr hpk l B hB α _ _ ρ0 hρ0 hpd0
    obtain ⟨Bw, hBw, rfl⟩ := hB
    set ρ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
      fun s => chanList p p' α (l ++ ((List.ofFn Bw).take s).flatten) ρ0 with hρdef
    set x : ℕ → ℝ := fun s => Rqc.Drel (ρ s) (haarCE p p' α (ρ s)) with hxdef
    have hρpd : ∀ s, (ρ s).PosDef := fun s => posDef_chanList p p' α _ hpd0
    have hρtr : ∀ s, (ρ s).trace.re = 1 := fun s => by
      simp only [hρdef, trace_chanList]
      exact hρ0.2
    have hgoal : chanList p p' α (l ++ (List.ofFn Bw).flatten) ρ0 = ρ N := by
      simp only [hρdef]
      rw [List.take_of_length_le (by simp)]
    rw [hgoal]
    show x N ≤ t
    have hE := isCondExp_haarCE (n := n) (q := q) p p' α
    have hx0 : 0 ≤ x 0 :=
      Rqc.Drel_nonneg (hρpd 0).posSemidef (hE.posDef (hρpd 0)) (hρtr 0) (by rw [hE.trace]; exact hρtr 0)
    have hxX : x 0 ≤ X := by
      refine (Drel_haarCE_le_index_n p p' α hq1 (hρpd 0) (hρtr 0)).trans ?_
      have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        rw [mul_comm (k : ℝ)]
        exact_mod_cast Nat.mul_le_mul_left n hpk
      rw [hXdef]
      nlinarith [mul_le_mul_of_nonneg_right hpk' hlq.le]
    have hstep : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + 0 := by
      intro s hsN
      have hsucc : ρ (s + 1) = chanList p p' α (Bw ⟨s, hsN⟩) (ρ s) := by
        simp only [hρdef]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hsN), Option.toList_some,
          List.flatten_append, List.flatten_singleton, List.getElem_ofFn, ← List.append_assoc,
          chanList_append p p' α (l ++ _)]
      have h := Drel_haarCE_sweep_le hq hγ hgap hs hr hpk hn2 hn hconn (hBw ⟨s, hsN⟩).1 (hρpd s) (hρtr s)
      rw [← hsucc, ← hcdef] at h
      have hx' : x (s + 1) = Rqc.vnEntropy (haarCE p p' α (ρ s)) - Rqc.vnEntropy (ρ (s + 1)) := by
        show Rqc.Drel (ρ (s + 1)) (haarCE p p' α (ρ (s + 1))) = _
        rw [Drel_haarCE_eq_vnEntropy_sub p p' α (hρpd _).posSemidef (hρtr _), hsucc, haarCE_chanList]
      have hxs : x s = Rqc.vnEntropy (haarCE p p' α (ρ s)) - Rqc.vnEntropy (ρ s) :=
        Drel_haarCE_eq_vnEntropy_sub p p' α (hρpd s).posSemidef (hρtr s)
      rw [add_zero]
      refine h.trans (le_of_eq ?_)
      rw [hxs, hx']
      ring
    have hNbig : (1 + c) * Real.log (X / t) ≤ N := by
      refine (mul_le_mul_of_nonneg_left hXt (by linarith)).trans ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
    simpa using Rqc.relax_rec_le_target hc0 le_rfl hX ht hx0 hxX hNbig hstep

end StrongKDesign

end
