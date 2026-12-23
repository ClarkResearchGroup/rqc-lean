import StrongKDesign.Tools.BellDefect.SweepStep
import StrongKDesign.Tools.BellDefect.SweepWindow
import StrongKDesign.Tools.SetChain.SweepClose

/-!
# Decay of the `Q`-sector entropy along consecutive graph sweeps

The windows `Bs 0, Bs 1, …` are graph sweeps of a connected graph `G` (`GraphSweep G g`), applied one after the other
with no gates between them to a positive definite state `ρ₀`. This file combines the weighted count of
`StrongKDesign/Tools/SetChain/SweepCount.lean`, the one-gate inequality `bellHq_gateStep`, the edge estimates of
`StrongKDesign/Tools/BellDefect/SweepWindow.lean` and the closing recursion `sweep_close`. It is Section 2.10 of
`Notes/strong_designs_unified.pdf`; no expansion of `G` is used.

## Main definitions

* `winState`: the state after `t` windows; `gst`: the state before gate `i` of window `t`;
* `swA`, `swA1`, `swA2`: the constants of the closing recursion.

## Main results

* `sum_edgeJ_le`: the edge terms of one window;
* `sweep_bellHq_sum_le`: the weighted count for the scaled Bell defects;
* `qsec_decay_of_family_sweep`: decay of the entropy from a cap on the Bell weights.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

/-! ## Combinatorics of one window -/

/-- A graph sweep of a connected graph has a gate across the boundary of every nonempty proper set. -/
theorem exists_cross_of_graphWin {G : SimpleGraph (Fin n)} (hconn : G.Connected) {B : List (Edge n)}
    (hB : GraphWin G g B) {A : Finset (Fin n)} (h1 : 1 ≤ A.card) (h2 : A.card < n) :
    ∃ i, ∃ h : i < B.length, SetChain.Cross (B[i]'h).1.1 (B[i]'h).1.2 A := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h1
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    have : A = Finset.univ := Finset.eq_univ_iff_forall.2 h
    rw [this, Finset.card_univ, Fintype.card_fin] at h2
    exact lt_irrefl _ h2
  obtain ⟨p, hp⟩ := SetChain.bd_nonempty G hconn hx hy
  obtain ⟨hp1, hp2, hadj⟩ := SetChain.mem_bd.1 hp
  obtain ⟨f, hf, hfe⟩ := hB.2 _ _ hadj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  refine ⟨i, hi, ?_⟩
  have h3 : s((B[i]'hi).1.1, (B[i]'hi).1.2) = s(p.1, p.2) := hfe
  unfold SetChain.Cross
  rcases Sym2.eq_iff.1 h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> tauto

/-- The gates of a list as a function on `ℕ`. -/
def gateFn (e₀ : Edge n) (B : List (Edge n)) (i : ℕ) : Fin n × Fin n := (B.getD i e₀).1

theorem gateFn_of_lt (e₀ : Edge n) {B : List (Edge n)} {i : ℕ} (h : i < B.length) :
    gateFn e₀ B i = (B[i]'h).1 := by
  unfold gateFn
  rw [List.getD_eq_getElem _ _ h]

/-- Every pair has at most `g + 1` gates in a `g`-sweep. -/
theorem cntE_gateFn_le (e₀ : Edge n) {B : List (Edge n)} (hB : IsGSweep g B) (f : Sym2 (Fin n)) :
    SetChain.cntE (gateFn e₀ B) 0 B.length f ≤ g + 1 := by
  induction f using Sym2.ind with
  | _ a b =>
    refine (Finset.card_le_card fun i hi => ?_).trans (card_siteIdx_le hB a)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have h3 : i < B.length := (Finset.mem_Ico.1 h1).2
    rw [gateFn_of_lt e₀ h3] at h2
    refine mem_siteIdx.2 ⟨h3, ?_⟩
    rcases Sym2.eq_iff.1 h2 with ⟨h4, _⟩ | ⟨_, h4⟩
    · exact Or.inl h4.symm
    · exact Or.inr h4.symm

/-- The site load of a family of blocks is at most `g + 1` times its edge load. -/
theorem site_load_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconn : ∀ i, ConnOn (Γ i) (A i))
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0) (v : Fin n) :
    ∑ i, (if v ∈ A i then w i else 0) ≤ ((g : ℝ) + 1) * ell0 := by
  classical
  set I := G.edgeFinset.filter fun z => v ∈ z with hI
  have h1 : ∀ i, (if v ∈ A i then w i else 0) ≤ ∑ z ∈ I, (if z ∈ Γ i then w i else 0) := by
    intro i
    have h0 : ∀ z ∈ I, 0 ≤ (if z ∈ Γ i then w i else 0) := fun z _ => by
      split_ifs
      · exact hw i
      · exact le_rfl
    by_cases hv : v ∈ A i
    · obtain ⟨y, hadj, hy⟩ := goodSet_inc (hsub i) (hconn i) v hv
      have hz : s(v, y) ∈ I := Finset.mem_filter.2 ⟨by simpa using hadj, Sym2.mem_mk_left _ _⟩
      have h2 := Finset.single_le_sum h0 hz
      simp only [hy, ↓reduceIte] at h2
      simpa only [hv, ↓reduceIte] using h2
    · simp only [hv, ↓reduceIte]
      exact Finset.sum_nonneg h0
  calc ∑ i, (if v ∈ A i then w i else 0) ≤ ∑ i, ∑ z ∈ I, (if z ∈ Γ i then w i else 0) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ z ∈ I, ∑ i, (if z ∈ Γ i then w i else 0) := Finset.sum_comm
    _ ≤ ∑ _z ∈ I, ell0 := Finset.sum_le_sum fun z _ => hmult z
    _ = (I.card : ℝ) * ell0 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_inc_le hB v) hell0

/-! ## The states along the windows -/

section States

variable {q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The state after `t` windows. -/
def winState (Bs : ℕ → List (Edge n)) (ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ
  | 0 => ρ₀
  | t + 1 => chanList p p' α (Bs t) (winState Bs ρ₀ t)

/-- The state before gate `i` of window `t`. -/
def gst (Bs : ℕ → List (Edge n)) (ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (t i : ℕ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  sweepState (gateSeq p p' α (Bs t)) (winState p p' α Bs ρ₀ t) i

variable (Bs : ℕ → List (Edge n)) {ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}

theorem gst_zero (t : ℕ) : gst p p' α Bs ρ₀ t 0 = winState p p' α Bs ρ₀ t := rfl

theorem gst_length (t : ℕ) : gst p p' α Bs ρ₀ t (Bs t).length = winState p p' α Bs ρ₀ (t + 1) :=
  sweepState_gateSeq p p' α (Bs t) _

theorem posDef_winState (hρ₀ : ρ₀.PosDef) (t : ℕ) : (winState p p' α Bs ρ₀ t).PosDef := by
  induction t with
  | zero => exact hρ₀
  | succ t ih => exact posDef_chanList p p' α (Bs t) ih

theorem trace_winState (t : ℕ) : (winState p p' α Bs ρ₀ t).trace = ρ₀.trace := by
  induction t with
  | zero => rfl
  | succ t ih => exact (trace_chanList p p' α (Bs t) _).trans ih

theorem posDef_gst (hρ₀ : ρ₀.PosDef) (t : ℕ) {i : ℕ} (hi : i ≤ (Bs t).length) :
    (gst p p' α Bs ρ₀ t i).PosDef :=
  (sweepState_posDef_trace _ (fun j _ => isCondExp_gateSeq p p' α (Bs t) j) (posDef_winState p p' α Bs hρ₀ t) i hi).1

theorem trace_gst (hρ₀ : ρ₀.PosDef) (t : ℕ) {i : ℕ} (hi : i ≤ (Bs t).length) :
    (gst p p' α Bs ρ₀ t i).trace = ρ₀.trace :=
  ((sweepState_posDef_trace _ (fun j _ => isCondExp_gateSeq p p' α (Bs t) j)
    (posDef_winState p p' α Bs hρ₀ t) i hi).2).trans (trace_winState p p' α Bs t)

theorem haarCE_winState (t : ℕ) : haarCE p p' α (winState p p' α Bs ρ₀ t) = haarCE p p' α ρ₀ := by
  induction t with
  | zero => rfl
  | succ t ih => exact (haarCE_chanList p p' α (Bs t) _).trans ih

/-- The entropy distance after `t` windows. -/
def swX (ρ₀ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (t : ℕ) : ℝ :=
  Rqc.Drel (winState p p' α Bs ρ₀ t) (haarCE p p' α (winState p p' α Bs ρ₀ t))

/-- The entropy produced in window `t` is `x t − x (t + 1)`. -/
theorem vnEntropy_winState_sub (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1) (t : ℕ) :
    Rqc.vnEntropy (winState p p' α Bs ρ₀ (t + 1)) - Rqc.vnEntropy (winState p p' α Bs ρ₀ t) =
      swX p p' α Bs ρ₀ t - swX p p' α Bs ρ₀ (t + 1) := by
  have h : ∀ t, swX p p' α Bs ρ₀ t =
      Rqc.vnEntropy (haarCE p p' α ρ₀) - Rqc.vnEntropy (winState p p' α Bs ρ₀ t) := fun t => by
    unfold swX
    rw [Drel_haarCE_eq_vnEntropy_sub p p' α (posDef_winState p p' α Bs hρ₀ t).posSemidef
      (by rw [trace_winState]; exact htr), haarCE_winState]
  rw [h, h]
  ring

/-- The entropy produced by the gates of window `t`. -/
theorem sum_Drel_gst (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1) (t : ℕ) :
    ∑ j ∈ Finset.range (Bs t).length, Rqc.Drel (gst p p' α Bs ρ₀ t j)
        (gateSeq p p' α (Bs t) j (gst p p' α Bs ρ₀ t j)) =
      swX p p' α Bs ρ₀ t - swX p p' α Bs ρ₀ (t + 1) := by
  rw [← vnEntropy_winState_sub p p' α Bs hρ₀ htr, ← gst_length]
  exact sum_Drel_sweepState_eq_vnEntropy_sub _ (fun j _ => isCondExp_gateSeq p p' α (Bs t) j)
    (posDef_winState p p' α Bs hρ₀ t) (by rw [trace_winState]; exact htr)

end States

/-! ## The edge terms of one window -/

section Decay

variable {q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The edge term of window `t`: it bounds the independent twirl of `z` at every time inside the window. -/
def edgeJ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (g k : ℕ) (Bs : ℕ → List (Edge n)) (ρ₀ : LatM) (t : ℕ)
    (z : Sym2 (Fin n)) : ℝ :=
  if z ∈ G.edgeSet then swK q k * (edgeDF (r + 1) (r' + 1) α (winState (r + 1) (r' + 1) α Bs ρ₀ t) z +
    8 * ((g : ℝ) + 1) * ∑ j ∈ touchIdx (Bs t) z, Rqc.Drel (gst (r + 1) (r' + 1) α Bs ρ₀ t j)
      (gateSeq (r + 1) (r' + 1) α (Bs t) j (gst (r + 1) (r' + 1) α Bs ρ₀ t j))) else 0

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Bs : ℕ → List (Edge n)}

theorem Drel_gate_nonneg {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (t : ℕ) {j : ℕ} (hj : j ≤ (Bs t).length) :
    0 ≤ Rqc.Drel (gst (r + 1) (r' + 1) α Bs ρ₀ t j)
      (gateSeq (r + 1) (r' + 1) α (Bs t) j (gst (r + 1) (r' + 1) α Bs ρ₀ t j)) :=
  (isCondExp_gateSeq _ _ α (Bs t) j).Drel_nonneg_of_posDef (posDef_gst _ _ α Bs hρ₀ t hj)

theorem edgeJ_nonneg (hq : 1 ≤ q) {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1) (t : ℕ) (z : Sym2 (Fin n)) :
    0 ≤ edgeJ G g k Bs ρ₀ t z := by
  unfold edgeJ
  split_ifs
  · refine mul_nonneg (swK_nonneg hq k) (add_nonneg ?_ (mul_nonneg (by positivity) ?_))
    · exact edgeDF_nonneg _ _ α (posDef_winState _ _ α Bs hρ₀ t) (by rw [trace_winState]; exact htr) z
    · exact Finset.sum_nonneg fun j hj => Drel_gate_nonneg hρ₀ t (lt_of_mem_touchIdx hj).le
  · exact le_rfl

/-- The edge terms of window `t`, summed over the edges. -/
theorem sum_edgeJ_le (hq : 1 ≤ q) (hB : ∀ t, GraphSweep G g (Bs t)) {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    {y : ℕ → ℝ} {ω : ℝ} (hy : ∀ t, ∑ z : Sym2 (Fin n), (if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (winState (r + 1) (r' + 1) α Bs ρ₀ t) z else 0) ≤ 1 / ω * y t) (t : ℕ) :
    ∑ z, edgeJ G g k Bs ρ₀ t z ≤ swK q k * (1 / ω) * y t + swK q k * (16 * ((g : ℝ) + 1) ^ 2) *
      (swX (r + 1) (r' + 1) α Bs ρ₀ t - swX (r + 1) (r' + 1) α Bs ρ₀ (t + 1)) := by
  have hK := swK_nonneg hq k
  set l : ℕ → ℝ := fun j => Rqc.Drel (gst (r + 1) (r' + 1) α Bs ρ₀ t j)
    (gateSeq (r + 1) (r' + 1) α (Bs t) j (gst (r + 1) (r' + 1) α Bs ρ₀ t j)) with hl
  have h1 : ∀ z, edgeJ G g k Bs ρ₀ t z = swK q k * (if z ∈ G.edgeSet then
      edgeDF (r + 1) (r' + 1) α (winState (r + 1) (r' + 1) α Bs ρ₀ t) z else 0) +
      swK q k * (8 * ((g : ℝ) + 1)) * (if z ∈ G.edgeSet then ∑ j ∈ touchIdx (Bs t) z, l j else 0) := by
    intro z
    unfold edgeJ
    split_ifs
    · ring
    · ring
  have h2 : ∑ z : Sym2 (Fin n), (if z ∈ G.edgeSet then ∑ j ∈ touchIdx (Bs t) z, l j else 0) =
      ∑ z ∈ G.edgeFinset, ∑ j ∈ touchIdx (Bs t) z, l j := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext z; simp [SimpleGraph.mem_edgeFinset]) fun _ _ => rfl
  have h3 := sum_edge_touch_le (hB t).1 (l := l) fun j hj => Drel_gate_nonneg hρ₀ t hj.le
  rw [show ∑ j ∈ Finset.range (Bs t).length, l j = _ from sum_Drel_gst _ _ α Bs hρ₀ htr t] at h3
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2]
  have h4 := mul_le_mul_of_nonneg_left (hy t) hK
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK (by positivity : 0 ≤ 8 * ((g : ℝ) + 1)))
  nlinarith only [h4, h5]

/-! ## The weighted count -/

/-- **The weighted count for the scaled Bell defects.** -/
theorem sweep_bellHq_sum_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hconn : G.Connected) (hn2 : 2 ≤ n)
    (hrk : (r + 1) + (r' + 1) ≤ k) (hB : ∀ t, GraphSweep G g (Bs t))
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0)
    {L : ℕ} (hmax : ∀ i, (A i).card ≤ L) (hLn : L ≤ n) (hL : 1 ≤ L)
    {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ t, ∀ i ≤ (Bs t).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re ≤ 3 * bellU q S) (s : ℕ) :
    ∑ i, w i * bellHq α sdR (stepBeta (sdB0 q k) 36) (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ s) ≤
      stepLam q (1 / 8) ^ s * ((∑ i, w i) * sdB q k r r') +
        sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i +
        sdCS q k r r' * lcF q k Δ / (1 - stepLam q (1 / 8)) *
          ∑ t ∈ Finset.range s, stepLam q (1 / 8) ^ t *
            (ell0 + 2 * (((g : ℝ) + 1) * ell0) * ((g : ℝ) + 1) * ((t : ℝ) + 1)) *
              ∑ z, edgeJ G g k Bs ρ₀ (s - 1 - t) z := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  set e₀ : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have hpd : ∀ t, ∀ i ≤ (Bs t).length, (gst (r + 1) (r' + 1) α Bs ρ₀ t i).PosDef :=
    fun t i hi => posDef_gst _ _ α Bs hρ₀ t hi
  have htri : ∀ t, ∀ i ≤ (Bs t).length, (gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re = 1 :=
    fun t i hi => by rw [trace_gst _ _ α Bs hρ₀ t hi]; exact htr
  have hlen : ∀ t, 1 ≤ (Bs t).length := fun t => by
    obtain ⟨i, hi, _⟩ := exists_cross_of_graphWin hconn (hB t).1 (A := {⟨0, by omega⟩}) (by simp) (by simp; omega)
    omega
  have hnext : ∀ t, ∀ i, ∀ hi : i < (Bs t).length, gst (r + 1) (r' + 1) α Bs ρ₀ t (i + 1) =
      gateCE (r + 1) (r' + 1) α ((Bs t)[i]'hi) (gst (r + 1) (r' + 1) α Bs ρ₀ t i) := fun t i hi => by
    show gateSeq (r + 1) (r' + 1) α (Bs t) i _ = _
    rw [gateSeq_of_lt _ _ α hi]
    rfl
  have key := SetChain.sweep_count (V := Fin n) (fun t => (Bs t).length) hlen (fun t => gateFn e₀ (Bs t))
    (fun t i S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (gst (r + 1) (r' + 1) α Bs ρ₀ t i))
    (fun t i S => Rqc.Drel (gst (r + 1) (r' + 1) α Bs ρ₀ t i)
      (latIndepCE (r + 1) (r' + 1) α S (gst (r + 1) (r' + 1) α Bs ρ₀ t i)))
    (edgeJ G g k Bs ρ₀) (lam := stepLam q (1 / 8)) (κ := sdCS q k r r') (b0 := sdB q k r r')
    (bL := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L) (cD := lcF q k Δ) (ℓ := ((g : ℝ) + 1) * ell0)
    (ℓE := ell0) (c := (g : ℝ) + 1) (L := L)
    hlam0.le (by linarith) (sdCS_nonneg hq k r r') (sdB_nonneg hq k r r')
    (div_nonneg (mul_nonneg (sdB_nonneg hq k r r') (by positivity)) (by positivity)) (lcF_nonneg hq1 k hΔ)
    (edgeJ_nonneg hq1 hρ₀ htr) (by positivity)
    (fun t => by simp only [gst_length, gst_zero])
    (fun t i hi => by
      have h := bellHq_gateStep (α := α) hq hrk ((Bs t)[i]'hi) (hpd t i (le_of_lt hi)) L
      rw [← hnext t i hi] at h
      rw [gateFn_of_lt e₀ hi]
      exact h)
    (fun t i hi => bellHq_empty hq1 hR _ (hpd t i hi))
    (fun t i hi S hS => bellHq_cap_le_top hq hR hB0 (by norm_num) S hS (hpd t i hi) (htri t i hi)
      (hcap t i hi S (by omega) hS.le))
    (fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | hne'
      · exact (bellHq_empty hq1 hR _ (hpd 0 0 (Nat.zero_le _))).trans_le (sdB_nonneg hq k r r')
      · exact bellHq_cap_le_const hq hR hB0 (by norm_num) S (hpd 0 0 (Nat.zero_le _)) (htri 0 0 (Nat.zero_le _))
          (hcap 0 0 (Nat.zero_le _) S (Finset.card_pos.mpr hne') hS))
    (fun t S h1 h2 => by
      obtain ⟨i, hi, hx⟩ := exists_cross_of_graphWin hconn (hB t).1 h1 (h2.trans_le hLn)
      exact ⟨i, hi, by rw [gateFn_of_lt e₀ hi]; exact hx⟩)
    (fun t f => by exact_mod_cast cntE_gateFn_le e₀ (hB t).1.1 f)
    (fun Γ' S => GoodSet G Γ' S ∧ Γ'.Nonempty)
    (fun Γ' S S' hS h => by
      obtain ⟨⟨h1, U, hU, hSU⟩, h2⟩ := h
      exact ⟨⟨h1, U, hU, hS.trans hSU⟩, h2⟩)
    (fun t i hi Γ' S h hx => by
      have hadj := (hB t).2 _ (List.getElem_mem hi)
      rw [gateFn_of_lt e₀ hi] at hx ⊢
      refine ⟨?_, Finset.insert_nonempty _ _⟩
      unfold SetChain.Cross at hx
      by_cases h1 : ((Bs t)[i]'hi).1.1 ∈ S
      · have h2 : ((Bs t)[i]'hi).1.2 ∉ S := fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
        exact (goodSet_step (p := ((Bs t)[i]'hi).1) h.1 (SetChain.mem_bd.2 ⟨h1, h2, hadj⟩)).1
      · have h2 : ((Bs t)[i]'hi).1.2 ∈ S := by tauto
        rw [Finset.insert_eq_of_mem h2, Sym2.eq_swap]
        exact (goodSet_step (p := (((Bs t)[i]'hi).1.2, ((Bs t)[i]'hi).1.1)) h.1
          (SetChain.mem_bd.2 ⟨h2, h1, hadj.symm⟩)).1)
    (fun t i hi Γ' S h => by
      obtain ⟨⟨hsub', U, hU, hSU⟩, hne'⟩ := h
      refine (Drel_latIndepCE_le_good G hq hΔ hgap hrk hsub' hU hne' hSU (hpd t i (le_of_lt hi))
        (htri t i (le_of_lt hi))).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (lcF_nonneg hq1 k hΔ)
      unfold edgeJ
      split_ifs
      · exact edgeDF_prefix_le hq1 hrk (hB t).1.1 (posDef_winState _ _ α Bs hρ₀ t) (le_of_lt hi) z
      · exact le_rfl)
    w hw s 0 w A Γ
    { nonneg := hw
      le := fun i => by rw [pow_zero, one_mul]
      size := fun i => Or.inr (hmax i)
      good := fun i => ⟨⟨hsub i, A i, hconnB i, subset_rfl⟩, hne i⟩
      site := site_load_le (hB 0).1 w A Γ hw hconnB hsub hell0 hmult }
    (fun f => by simpa using hmult f)
  simpa only [gst_zero, Nat.zero_add, Nat.cast_zero, zero_add] using key

/-! ## Decay -/

/-- The static coefficient. -/
def swA (q k g : ℕ) (Δ : ℝ) (ell0 : ℝ) (amax : ℕ) : ℝ := ell0 * lcE q k Δ amax * arbPsweep q k g

/-- The memory coefficient, without the edge constants. -/
def swW (q k r r' g : ℕ) (Δ : ℝ) (ell0 : ℝ) (amin : ℕ) : ℝ :=
  1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ / (1 - stepLam q (1 / 8))) *
    (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2)) * swK q k

/-- **Decay of the `Q`-sector entropy along consecutive graph sweeps**, from a cap on the Bell weights at every time.
The family `(w, A, Γ)` contains the edge blocks (weight `ω`) and the interval blocks of a mixture of orders. -/
theorem qsec_decay_of_family_sweep (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hconn : G.Connected) (hn2 : 2 ≤ n) (hrk : (r + 1) + (r' + 1) ≤ k) (hB : ∀ t, GraphSweep G g (Bs t))
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (Γ : ι → Finset (Sym2 (Fin n)))
    (hw : ∀ i, 0 ≤ w i) (hconnB : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ}
    (hmin : ∀ i, amin ≤ (A i).card) (hmax : ∀ i, (A i).card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ} (hell0 : 0 ≤ ell0)
    (hmult : ∀ z, ∑ i, (if z ∈ Γ i then w i else 0) ≤ ell0)
    (φ : {z // z ∈ G.edgeFinset} → ι) (hφ : Function.Injective φ) {ω : ℝ} (hω : 0 < ω)
    (hwφ : ∀ z, w (φ z) = ω) (hmem : ∀ z x, x ∈ z.1 → x ∈ A (φ z))
    {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1)
    (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hnM : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    {L : ℕ} (haL : amax ≤ L) (hL : 1 ≤ L) (hLn : L ≤ n)
    {ρ₀ : LatM} (hρ₀ : ρ₀.PosDef) (htr : ρ₀.trace.re = 1)
    (hcap : ∀ t, ∀ i ≤ (Bs t).length, ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ L →
      (bellK α S * gst (r + 1) (r' + 1) α Bs ρ₀ t i).trace.re ≤ 3 * bellU q S)
    {mu : ℝ} (hmu0 : 0 < mu) (hlo : (1 + mu) * stepLam q (1 / 8) < 1)
    (hsmall1 : lem7C q r r' amax * ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
      (swW q k r r' g Δ ell0 amin * (1 / ω)) ≤ 1 / 4)
    (hsmall2 : (swA q k g Δ ell0 amax * (1 + mu) + lem7C q r r' amax *
      ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
        (swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * (pfGamma * (3 * M)) * mu ≤ 1 / 4)
    {T : ℕ} (hT : 1 ≤ T) :
    swX (r + 1) (r' + 1) α Bs ρ₀ T ≤
      2 * (pfGamma * (3 * M)) * ((swA q k g Δ ell0 amax * (1 + mu) + lem7C q r r' amax *
        ((1 + mu) / (1 - (1 + mu) * stepLam q (1 / 8)) ^ 2) *
          (swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))) * swX (r + 1) (r' + 1) α Bs ρ₀ 0 +
        lem7C q r r' amax * (1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r') /
          (1 - (1 + mu) * stepLam q (1 / 8))) +
        (∑ i, w i * Rqc.Drel ρ₀ (latIndepCE (r + 1) (r' + 1) α (A i) ρ₀)) / 4) / (1 + mu) ^ T
      + 2 * (pfGamma * (3 * M)) * lem7C q r r' amax * (1 / (q : ℝ) ^ amin *
          (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i)) * (1 + mu) / mu := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hβ : ∀ m, 0 ≤ stepBeta (sdB0 q k) 36 m := stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num)
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hpd := fun t => posDef_winState (r + 1) (r' + 1) α Bs hρ₀ t
  have htrt : ∀ t, (winState (r + 1) (r' + 1) α Bs ρ₀ t).trace.re = 1 := fun t => by
    rw [trace_winState]; exact htr
  have hpq : (0 : ℝ) ≤ 1 / (q : ℝ) ^ amin := by positivity
  have hW0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hb := sdB_nonneg hq k r r'
  have hmc : 0 ≤ sdCS q k r r' * lcF q k Δ / (1 - stepLam q (1 / 8)) :=
    div_nonneg (mul_nonneg (sdCS_nonneg hq k r r') (lcF_nonneg hq1 k hΔ)) (by linarith)
  have hWm : 0 ≤ swW q k r r' g Δ ell0 amin :=
    mul_nonneg (mul_nonneg (mul_nonneg hpq hmc) (by positivity)) (swK_nonneg hq1 k)
  have hPs : 0 ≤ arbPsweep q k g := by
    unfold arbPsweep
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq1)
    positivity
  have hprod : ∀ t, 0 ≤ swX (r + 1) (r' + 1) α Bs ρ₀ t - swX (r + 1) (r' + 1) α Bs ρ₀ (t + 1) := fun t => by
    rw [← sum_Drel_gst _ _ α Bs hρ₀ htr t]
    exact Finset.sum_nonneg fun j hj => Drel_gate_nonneg hρ₀ t (Finset.mem_range.1 hj).le
  set y : ℕ → ℝ := fun t => ∑ i, w i * Rqc.Drel (winState (r + 1) (r' + 1) α Bs ρ₀ t)
    (latIndepCE (r + 1) (r' + 1) α (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ t)) with hy
  have hy0 : ∀ t, 0 ≤ y t := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Drel_latIndepCE_nonneg _ (hpd t))
  have hJ := sum_edgeJ_le (k := k) hq1 hB hρ₀ htr (y := y) (ω := ω)
    fun t => sum_edgeDF_le_blocks w A G hq1 φ hφ hω hwφ hmem hw (hpd t) (htrt t)
  refine sweep_close (x := swX (r + 1) (r' + 1) α Bs ρ₀) (y := y)
    (Z := fun t => ∑ i, w i * bellH α sdR (A i) (winState (r + 1) (r' + 1) α Bs ρ₀ t))
    (a := swA q k g Δ ell0 amax) (β := lem7C q r r' amax) (C0 := pfGamma * (3 * M))
    (A1 := swW q k r r' g Δ ell0 amin * (1 / ω))
    (A2 := swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2))
    (F0 := 1 / (q : ℝ) ^ amin * ((∑ i, w i) * sdB q k r r'))
    (F1 := 1 / (q : ℝ) ^ amin * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L * ∑ i, w i))
    (lam := stepLam q (1 / 8)) (mu := mu)
    (mul_nonneg (mul_nonneg hell0 (lcE_nonneg hq1 k hΔ amax)) hPs) (lem7C_nonneg hq1 r r' amax)
    (mul_nonneg (Real.exp_pos _).le (by positivity)) (mul_nonneg hWm (by positivity))
    (mul_nonneg hWm (by positivity)) (mul_nonneg hpq (mul_nonneg hW0 hb))
    (mul_nonneg hpq (mul_nonneg (div_nonneg (mul_nonneg hb (by positivity)) (by positivity)) hW0))
    hlam0.le hmu0 hlo
    (fun t => (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hpd t)) hy0
    (fun t => by linarith [hprod t])
    (fun t => haarCE_le_family_mix w A hq hrk π hπ0 hπ1 v hM hnM ψ hψ hwψ hsubψ hw (hpd t) (htrt t))
    (fun t => ?_) (fun s => ?_) hsmall1 hsmall2 hT
  · -- the static bound at the end of window `t`
    have h1 := static_blocks w A Γ G hq hΔ hgap hrk one_le_sdR hw hconnB hne hsub hmin hmax hd hmult
      (hpd (t + 1)) (htrt (t + 1))
    rw [← sum_edgeFinset_edgeDE] at h1
    have h2 := sum_edgeDE_le_production hq1 hrk (hB t).1 (hpd t) (htrt t)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hell0 (lcE_nonneg hq1 k hΔ amax))
    have h4 := vnEntropy_winState_sub (r + 1) (r' + 1) α Bs hρ₀ htr t
    have h5 : winState (r + 1) (r' + 1) α Bs ρ₀ (t + 1) =
      chanList (r + 1) (r' + 1) α (Bs t) (winState (r + 1) (r' + 1) α Bs ρ₀ t) := rfl
    rw [← h5, h4, ← mul_assoc] at h3
    show y (t + 1) ≤ _
    unfold swA
    linarith
  · -- the memory bound
    have h1 := sum_bellH_le_bellHq (α := α) w A hw hmin hβ hq1 hR (hpd (s + 1))
    have h2 := sweep_bellHq_sum_le hq hΔ hgap hconn hn2 hrk hB w A Γ hw hconnB hne hsub hell0 hmult
      (fun i => (hmax i).trans haL) hLn hL hρ₀ htr hcap (s + 1)
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hpq)).trans ?_
    have h3 : ∑ t ∈ Finset.range (s + 1), stepLam q (1 / 8) ^ t *
        (ell0 + 2 * (((g : ℝ) + 1) * ell0) * ((g : ℝ) + 1) * ((t : ℝ) + 1)) *
          ∑ z, edgeJ G g k Bs ρ₀ (s + 1 - 1 - t) z ≤
        ∑ t ∈ Finset.range (s + 1), (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * swK q k) *
          (((t : ℝ) + 1) * stepLam q (1 / 8) ^ t * (1 / ω * y (s - t) + 16 * ((g : ℝ) + 1) ^ 2 *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1)))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hl : ell0 + 2 * (((g : ℝ) + 1) * ell0) * ((g : ℝ) + 1) * ((t : ℝ) + 1) ≤
          ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1) := by nlinarith [mul_nonneg hell0 ht0]
      have hpw : 0 ≤ stepLam q (1 / 8) ^ t := pow_nonneg hlam0.le t
      have hj := hJ (s - t)
      have hj0 : 0 ≤ ∑ z, edgeJ G g k Bs ρ₀ (s - t) z :=
        Finset.sum_nonneg fun z _ => edgeJ_nonneg hq1 hρ₀ htr _ z
      rw [Nat.add_sub_cancel]
      calc _ ≤ stepLam q (1 / 8) ^ t * (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1)) *
            ∑ z, edgeJ G g k Bs ρ₀ (s - t) z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hpw) hj0
        _ ≤ stepLam q (1 / 8) ^ t * (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2) * ((t : ℝ) + 1)) * _ :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hmc) hpq
    rw [← Finset.mul_sum] at h4
    have h5 : ∑ t ∈ Finset.range (s + 1), ((t : ℝ) + 1) * stepLam q (1 / 8) ^ t *
        (swW q k r r' g Δ ell0 amin * (1 / ω) * y (s - t) +
          swW q k r r' g Δ ell0 amin * (16 * ((g : ℝ) + 1) ^ 2) *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) =
        swW q k r r' g Δ ell0 amin * ∑ t ∈ Finset.range (s + 1), ((t : ℝ) + 1) * stepLam q (1 / 8) ^ t *
          (1 / ω * y (s - t) + 16 * ((g : ℝ) + 1) ^ 2 *
            (swX (r + 1) (r' + 1) α Bs ρ₀ (s - t) - swX (r + 1) (r' + 1) α Bs ρ₀ (s - t + 1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h5]
    unfold swW
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ring)) le_rfl) (h4.trans (le_of_eq (by ring)))

end Decay

end StrongKDesign

end
