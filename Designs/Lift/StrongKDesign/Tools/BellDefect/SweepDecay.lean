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

/-- The memory coefficient, without the edge constants. -/
def swW (q k r r' g : ℕ) (Δ : ℝ) (ell0 : ℝ) (amin : ℕ) : ℝ :=
  1 / (q : ℝ) ^ amin * (sdCS q k r r' * lcF q k Δ / (1 - stepLam q (1 / 8))) *
    (ell0 * (1 + 2 * ((g : ℝ) + 1) ^ 2)) * swK q k

end Decay

end StrongKDesign

end
