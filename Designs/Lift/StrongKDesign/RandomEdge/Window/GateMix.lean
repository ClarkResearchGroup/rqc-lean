import StrongKDesign.BlockMiddle.GlueChain
import StrongKDesign.Middle.Iso
import StrongKDesign.Middle.Pinch
import StrongKDesign.RandomEdge.Window.MapErr

/-!
# Mixtures of circuits: invariances, crossing decompositions, retry (rows X2, X3, X5)

Notation of `StrongKDesign/RandomEdge/Window/Defs.lean`. The basic facts on `GateMix` (trace, positivity, dual) are in
`StrongKDesign/RandomEdge/Window/MapErr.lean`.

## Main results

* X2: a mixture maps states to states (`GateMix.mem_stateSet`, `GateMix.posDef`), is absorbed by the global twirl
  (`GateMix.haarCE_ev`, `GateMix.ev_haarCE`), does not increase `D(·‖E·)` (`GateMix.Drel_haarCE_le`), commutes with
  multiplication by commutant elements (`GateMix.mul_ev`, `GateMix.ev_mul`, `GateMix.pinch`) and with the transport to a
  lower sector (`GateMix.polarIso`);
* X3: for `w = (1 − b) v + b u`: quiet runs (`win_quiet_split`), first crossing (`win_first_cross`), exactly one crossing
  (`win_oneCross_split`), absorption of inner gates by `P = winP A` (`win_P_P`, `win_P_inner`, `win_inner_P`), and the
  ideal seed `(P O)^j P = c^j (P U)^j P` (`win_seed_eq`);
* X5: retry (`win_retry`): if `F = G + r`, where `G` has mass `c`, and `T F^i G` is within `c δ` of `c E` for all `i`,
  then `T F^J` is within `δ + (1 − c)^J` of `E`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Invariances (X2) -/

section X2

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {a : WinAlg n} {c : ℝ}

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

theorem GateMix.posDef (h : GateMix c a) (hc : 0 < c) {X : SecM} (hX : X.PosDef) : (winEv q p p' α a X).PosDef := by
  have h1 : GateMix 1 (c⁻¹ • a) := (h.smul (inv_nonneg.mpr hc.le)).congr (inv_mul_cancel₀ hc.ne')
  have h2 : (winEv q p p' α (c⁻¹ • a) X).PosDef :=
    Rqc.posDef_map_of_unital _ (fun _ hY => h1.posSemidef hY) (by rw [h1.map_one, Complex.ofReal_one, one_smul]) hX
  have h3 : a = c • c⁻¹ • a := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [h3, winEv_smul_apply]
  exact h2.smul hc

theorem GateMix.mem_stateSet (h : GateMix 1 a) {X : SecM} (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) :
    winEv q p p' α a X ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨h.posSemidef hX.1, by rw [h.re_trace, hX.2, one_mul]⟩

theorem GateMix.haarCE_ev (h : GateMix c a) (X : SecM) :
    haarCE p p' α (winEv q p p' α a X) = (c : ℂ) • haarCE p p' α X := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, haarCE_gateCE, Complex.ofReal_one, one_smul]
  | region S => rw [winEv_winR, haarCE_regionCE, Complex.ofReal_one, one_smul]
  | smul _ _ ih => rw [win_ev_smul, LinearMap.map_smul, ih, smul_smul, Complex.ofReal_mul]
  | add _ _ h1 h2 => rw [winEv_add_apply, map_add, h1, h2, Complex.ofReal_add, add_smul]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, h1, h2, smul_smul, Complex.ofReal_mul]

theorem GateMix.ev_haarCE (h : GateMix c a) (X : SecM) :
    winEv q p p' α a (haarCE p p' α X) = (c : ℂ) • haarCE p p' α X := by
  induction h with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, gateCE_haarCE, Complex.ofReal_one, one_smul]
  | region S => rw [winEv_winR, regionCE_haarCE, Complex.ofReal_one, one_smul]
  | smul _ _ ih => rw [win_ev_smul, ih, smul_smul, Complex.ofReal_mul]
  | add _ _ h1 h2 => rw [winEv_add_apply, h1, h2, Complex.ofReal_add, add_smul]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, h2, LinearMap.map_smul, h1, smul_smul, Complex.ofReal_mul, mul_comm]

/-- A mixture of mass one does not increase the relative entropy to the global twirl. -/
theorem GateMix.Drel_haarCE_le (h : GateMix 1 a) {ρ : SecM} (hρ : ρ.PosDef) (_htr : ρ.trace.re = 1) :
    Rqc.Drel (winEv q p p' α a ρ) (haarCE p p' α (winEv q p p' α a ρ)) ≤ Rqc.Drel ρ (haarCE p p' α ρ) := by
  have h1 : haarCE p p' α (winEv q p p' α a ρ) = winEv q p p' α a (haarCE p p' α ρ) := by
    rw [h.haarCE_ev, h.ev_haarCE]
  rw [h1]
  exact Rqc.Drel_map_le_of_unital _ (fun _ hY => h.posSemidef hY)
    (fun Y => by rw [h.trace, Complex.ofReal_one, one_mul]) (by rw [h.map_one, Complex.ofReal_one, one_smul]) hρ
    ((isCondExp_haarCE p p' α).posDef hρ)

/-- Commutant elements pass through a mixture, on the left. -/
theorem GateMix.mul_ev {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    P * winEv q p p' α a X = winEv q p p' α a (P * X) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e =>
    rw [winEv_winG]
    exact (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g)) X).symm
  | region S =>
    rw [winEv_winR]
    exact (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (regionRep S)) (fun g => hP (regionRep S g)) X).symm
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.mul_smul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.mul_add, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

/-- Commutant elements pass through a mixture, on the right. -/
theorem GateMix.ev_mul {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    winEv q p p' α a X * P = winEv q p p' α a (X * P) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e =>
    rw [winEv_winG]
    exact (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g)) X).symm
  | region S =>
    rw [winEv_winR]
    exact (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (regionRep S)) (fun g => hP (regionRep S g)) X).symm
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.smul_mul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.add_mul, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

/-- A mixture commutes with the pinching by a commutant element. -/
theorem GateMix.pinch {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    Rqc.pinch P (winEv q p p' α a X) = winEv q p p' α a (Rqc.pinch P X) := by
  have hQ : Rqc.InRepCommutant (parRepA p p' α) (1 - P) := fun g => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP g]
  rw [Rqc.pinch_apply, Rqc.pinch_apply, map_add, h.mul_ev hP, h.ev_mul hP, h.mul_ev hQ, h.ev_mul hQ]

/-- The polar isometry of a sector intertwiner transports a mixture. -/
theorem GateMix.polarIso {r r' : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {V : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ} (hV : IsSectorIntertwiner p p' r r' α β V)
    (h : GateMix c a) (X : SecM) :
    Rqc.polarIso V * winEv q p p' α a X * (Rqc.polarIso V)ᴴ =
      winEv q r r' β a (Rqc.polarIso V * X * (Rqc.polarIso V)ᴴ) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, winEv_winG, polarIso_gateCE hV]
  | region S =>
    rw [winEv_winR, winEv_winR]
    exact Rqc.polarIso_groupTwirl _ ((parRepA p p' α).comp (regionRep S)) ((parRepA r r' β).comp (regionRep S))
      (fun g => hV (regionRep S g)) X
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.mul_smul, Matrix.smul_mul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.mul_add, Matrix.add_mul, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

end X2

/-- Every mixture of mass `c` is absorbed by the global twirl applied afterwards. -/
theorem GateMix.winE_mul {a : WinAlg n} {c : ℝ} (h : GateMix c a) : WinEq q (winE * a) (c • winE) := by
  intro p p' α _ _
  refine LinearMap.ext fun X => ?_
  rw [winEv_mul_apply, win_ev_smul, winEv_winE, h.haarCE_ev]

/-! ## Decomposition by crossing gates (X3) -/

section X3

variable {w v u : Edge n → ℝ} {A : Finset (Fin n)} {b : ℝ}

/-- X3: quiet runs. -/
theorem win_quiet_split (h : WinSplit w A b v u) (N : ℕ) :
    WinSplits (winAvg w ^ N) ((1 - b) ^ N) ((1 - b) ^ N • winAvg v ^ N) := by
  have h1 : WinSplits (winAvg w) (1 - b) ((1 - b) • winAvg v) :=
    ⟨(h.inner.gateMix.smul (by linarith [h.b_le])).congr (mul_one _), b • winAvg u,
      (h.cross.gateMix.smul h.b_pos.le).congr (by ring), h.winAvg_eq⟩
  have h2 := h1.pow N
  rwa [smul_pow] at h2

/-- X3: decomposition by the first crossing gate. -/
theorem win_first_cross (h : WinSplit w A b v u) (H : ℕ) :
    winAvg w ^ H = (1 - b) ^ H • winAvg v ^ H +
      ∑ i ∈ Finset.range H, (b * (1 - b) ^ i) • (winAvg w ^ (H - 1 - i) * winAvg u * winAvg v ^ i) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have e1 : winAvg w * ((1 - b) ^ H • winAvg v ^ H) =
        (1 - b) ^ (H + 1) • winAvg v ^ (H + 1) + (b * (1 - b) ^ H) • (winAvg u * winAvg v ^ H) := by
      rw [h.winAvg_eq, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_succ', ← pow_succ']
    have e2 : winAvg w * ∑ i ∈ Finset.range H, (b * (1 - b) ^ i) •
          (winAvg w ^ (H - 1 - i) * winAvg u * winAvg v ^ i) =
        ∑ i ∈ Finset.range H, (b * (1 - b) ^ i) • (winAvg w ^ (H + 1 - 1 - i) * winAvg u * winAvg v ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ', show H - 1 - i + 1 = H + 1 - 1 - i by omega]
    rw [pow_succ', ih, mul_add, e1, e2, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    abel

theorem win_one_succ (b : ℝ) (v u : Edge n → ℝ) (H : ℕ) :
    winOne b v u (H + 1) = (1 - b) • (winAvg v * winOne b v u H) + (b * (1 - b) ^ H) • (winAvg u * winAvg v ^ H) := by
  unfold winOne
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, smul_add]
  congr 1
  rcases H with _ | H
  · simp
  · rw [mul_smul_comm, smul_smul, Finset.mul_sum, Nat.add_sub_cancel]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show H - i + 1 = H + 1 - i by omega]

theorem win_oneC_succ (b : ℝ) (H : ℕ) : winOneC b (H + 1) = (1 - b) * winOneC b H + b * (1 - b) ^ H := by
  unfold winOneC
  rcases H with _ | H
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- X3: exactly one crossing. -/
theorem win_oneCross_split (h : WinSplit w A b v u) (H : ℕ) :
    WinSplits (winAvg w ^ H) (winOneC b H) (winOne b v u H) := by
  have hb := h.b_pos
  have hb1 : 0 ≤ 1 - b := by linarith [h.b_le]
  have mΨ := h.inner.gateMix
  have mU := h.cross.gateMix
  suffices hs : GateMix (winOneC b H) (winOne b v u H) ∧
      ∃ r, GateMix (1 - (1 - b) ^ H - winOneC b H) r ∧
        winAvg w ^ H = (1 - b) ^ H • winAvg v ^ H + winOne b v u H + r by
    obtain ⟨h1, r, hr, he⟩ := hs
    refine ⟨h1, (1 - b) ^ H • winAvg v ^ H + r,
      (((mΨ.pow_one H).smul (pow_nonneg hb1 H)).add hr).congr (by ring), ?_⟩
    rw [he]
    abel
  induction H with
  | zero =>
    refine ⟨?_, 0, GateMix.zero.congr (by simp [winOneC]), by simp [winOne]⟩
    simpa [winOneC, winOne] using GateMix.zero (n := n)
  | succ H ih =>
    obtain ⟨h1, r, hr, he⟩ := ih
    have hp := pow_nonneg hb1 H
    refine ⟨?_, b • (winAvg u * winOne b v u H) + winAvg w * r, ?_, ?_⟩
    · rw [win_one_succ, win_oneC_succ]
      exact ((((mΨ.mul h1).smul hb1).add ((mU.mul_one' (mΨ.pow_one H)).smul (mul_nonneg hb.le hp)))).congr (by ring)
    · refine (((mU.mul h1).smul hb.le).add (h.isProbW.gateMix.mul hr)).congr ?_
      rw [win_oneC_succ]
      ring
    · have e1 : winAvg w * ((1 - b) ^ H • winAvg v ^ H) =
          (1 - b) ^ (H + 1) • winAvg v ^ (H + 1) + (b * (1 - b) ^ H) • (winAvg u * winAvg v ^ H) := by
        rw [h.winAvg_eq, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_succ', ← pow_succ']
      have e2 : winAvg w * winOne b v u H =
          (1 - b) • (winAvg v * winOne b v u H) + b • (winAvg u * winOne b v u H) := by
        rw [h.winAvg_eq, add_mul, smul_mul_assoc, smul_mul_assoc]
      rw [pow_succ', he, mul_add, mul_add, e1, e2, win_one_succ]
      abel

theorem win_P_P (A : Finset (Fin n)) : WinEq q (winP A * winP A) (winP A) := by
  intro p p' α _ _
  refine LinearMap.ext fun X => ?_
  have hc : ∀ Y, regionCE (q := q) p p' α A (regionCE p p' α Aᶜ Y) = regionCE p p' α Aᶜ (regionCE p p' α A Y) :=
    fun Y => LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) p p' α (disjoint_compl_right (a := A))) Y
  rw [winEv_mul_apply]
  simp only [winEv_winP_apply]
  rw [← hc (regionCE p p' α Aᶜ X), (isCondExp_regionCE p p' α Aᶜ).idem, (isCondExp_regionCE p p' α A).idem]

/-- One inner gate is absorbed by `P`, on both sides. -/
theorem win_P_gate {e : Edge n} (he : ¬ IsConflict A e) :
    WinEq q (winP A * winG e) (winP A) ∧ WinEq q (winG e * winP A) (winP A) := by
  have hc : ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      regionCE (q := q) p p' α A (regionCE p p' α Aᶜ Y) = regionCE p p' α Aᶜ (regionCE p p' α A Y) :=
    fun p p' α _ _ Y =>
      LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) p p' α (disjoint_compl_right (a := A))) Y
  have hcase : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∈ Aᶜ ∧ e.1.2 ∈ Aᶜ) := by
    unfold IsConflict at he
    simp only [Finset.mem_compl]
    tauto
  constructor
  · intro p p' α _ _
    refine LinearMap.ext fun X => ?_
    rw [winEv_mul_apply, winEv_winG, winEv_winP_apply, winEv_winP_apply]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hc, regionCE_gateCE p p' α e h1 h2, hc]
    · rw [regionCE_gateCE p p' α e h1 h2]
  · intro p p' α _ _
    refine LinearMap.ext fun X => ?_
    rw [winEv_mul_apply, winEv_winG, winEv_winP_apply]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [gateCE_regionCE p p' α e h1 h2]
    · rw [hc, gateCE_regionCE p p' α e h1 h2]

theorem win_eq_sum {ι : Type*} (s : Finset ι) {a a' : ι → WinAlg n} (h : ∀ i ∈ s, WinEq q (a i) (a' i)) :
    WinEq q (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  intro p p' α _ _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi p p' α

theorem win_P_inner {v : Edge n → ℝ} (hv : IsProbW v) (hs : ∀ e, IsConflict A e → v e = 0) :
    WinEq q (winP A * winAvg v) (winP A) := by
  have h1 : winP A = ∑ e, v e • winP A := by rw [← Finset.sum_smul, hv.2, one_smul]
  have h2 : WinEq q (winP A * winAvg v) (∑ e, v e • winP A) := by
    rw [winAvg, Finset.mul_sum]
    refine win_eq_sum _ fun e _ => ?_
    rw [mul_smul_comm]
    by_cases he : IsConflict A e
    · rw [hs e he, zero_smul, zero_smul]
      exact WinEq.refl _
    · exact (win_P_gate he).1.smul _
  rwa [← h1] at h2

theorem win_inner_P {v : Edge n → ℝ} (hv : IsProbW v) (hs : ∀ e, IsConflict A e → v e = 0) :
    WinEq q (winAvg v * winP A) (winP A) := by
  have h1 : winP A = ∑ e, v e • winP A := by rw [← Finset.sum_smul, hv.2, one_smul]
  have h2 : WinEq q (winAvg v * winP A) (∑ e, v e • winP A) := by
    rw [winAvg, Finset.sum_mul]
    refine win_eq_sum _ fun e _ => ?_
    rw [smul_mul_assoc]
    by_cases he : IsConflict A e
    · rw [hs e he, zero_smul, zero_smul]
      exact WinEq.refl _
    · exact (win_P_gate he).2.smul _
  rwa [← h1] at h2

theorem win_P_inner_pow {v : Edge n → ℝ} (hv : IsProbW v) (hs : ∀ e, IsConflict A e → v e = 0) (m : ℕ) :
    WinEq q (winP A * winAvg v ^ m) (winP A) := by
  induction m with
  | zero => rw [pow_zero, mul_one]; exact WinEq.refl _
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    exact (ih.mul (WinEq.refl _)).trans (win_P_inner hv hs)

theorem win_inner_P_pow {v : Edge n → ℝ} (hv : IsProbW v) (hs : ∀ e, IsConflict A e → v e = 0) (m : ℕ) :
    WinEq q (winAvg v ^ m * winP A) (winP A) := by
  induction m with
  | zero => rw [pow_zero, one_mul]; exact WinEq.refl _
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact ((WinEq.refl _).mul ih).trans (win_inner_P hv hs)

theorem win_oneCross_eq (h : WinSplit w A b v u) (H : ℕ) :
    WinEq q (winP A * winOne b v u H * winP A) (winOneC b H • (winP A * winAvg u * winP A)) := by
  have e1 : winP A * winOne b v u H * winP A = (b * (1 - b) ^ (H - 1)) • ∑ i ∈ Finset.range H,
      (winP A * winAvg v ^ (H - 1 - i)) * winAvg u * (winAvg v ^ i * winP A) := by
    unfold winOne
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
  have e2 : winOneC b H • (winP A * winAvg u * winP A) = (b * (1 - b) ^ (H - 1)) • ∑ i ∈ Finset.range H,
      winP A * winAvg u * winP A := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    unfold winOneC
    congr 1
    ring
  rw [e1, e2]
  exact (win_eq_sum _ fun i _ => ((win_P_inner_pow h.inner h.inner_supp _).mul (WinEq.refl _)).mul
    (win_inner_P_pow h.inner h.inner_supp _)).smul _

/-- X3: the ideal seed. -/
theorem win_seed_eq (h : WinSplit w A b v u) (H j : ℕ) :
    WinEq q ((winP A * winOne b v u H) ^ j * winP A) (winOneC b H ^ j • ((winP A * winAvg u) ^ j * winP A)) := by
  induction j with
  | zero => simpa using WinEq.refl (q := q) (winP A)
  | succ j ih =>
    have e1 : (winP A * winOne b v u H) ^ (j + 1) * winP A =
        (winP A * winOne b v u H) ^ j * (winP A * winOne b v u H * winP A) := by
      rw [pow_succ, mul_assoc]
    have e2 : (winP A * winOne b v u H) ^ j * (winOneC b H • (winP A * winAvg u * winP A)) =
        winOneC b H • ((winP A * winOne b v u H) ^ j * winP A * (winAvg u * winP A)) := by
      rw [mul_smul_comm]
      simp only [mul_assoc]
    have e3 : winOneC b H ^ (j + 1) • ((winP A * winAvg u) ^ (j + 1) * winP A) =
        winOneC b H • ((winOneC b H ^ j • ((winP A * winAvg u) ^ j * winP A)) * (winAvg u * winP A)) := by
      rw [smul_mul_assoc, smul_smul, pow_succ', pow_succ (winP A * winAvg u)]
      simp only [mul_assoc]
    rw [e1, e3]
    refine ((WinEq.refl _).mul (win_oneCross_eq h H)).trans ?_
    rw [e2]
    exact (ih.mul (WinEq.refl _)).smul _

end X3

/-! ## Retry (X5) -/

/-- X5: `F = G + r`, `G` of mass `c`; if `T F^i G` is within `c δ` of `c E` for all `i`, then `T F^J` is within
`δ + (1 − c)^J` of `E`. -/
theorem win_retry {F T G : WinAlg n} {c δ : ℝ} (hT : GateMix 1 T) (hF : WinSplits F c G) (hc : c ≤ 1)
    (hδ : 0 ≤ δ) (hG : ∀ i : ℕ, WinErr q k (T * F ^ i * G) (c • winE) (c * δ)) (J : ℕ) :
    WinErr q k (T * F ^ J) winE (δ + (1 - c) ^ J) := by
  have _ := hc
  obtain ⟨-, r, hr, hFr⟩ := hF
  induction J with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact (win_err_le_one hT gateMix_winE).mono (by linarith)
  | succ J ih =>
    have e1 : T * F ^ (J + 1) = T * F ^ J * G + T * F ^ J * r := by
      rw [pow_succ, ← mul_assoc, ← mul_add, ← hFr]
    have e2 : (winE : WinAlg n) = c • winE + (1 - c) • winE := by rw [← add_smul, add_sub_cancel, one_smul]
    have h1 := (ih.mul_right hr).trans hr.winE_mul.winErr
    have h2 := (hG J).add h1
    rw [← e1, ← e2] at h2
    refine h2.mono (le_of_eq ?_)
    ring

end StrongKDesign

end
