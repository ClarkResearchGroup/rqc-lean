import StrongKDesign.Middle.PairCentral
import StrongKDesign.RandomEdge.Window.Mix

/-!
# Sector induction for mixtures of circuits (row K2)

Notation of `StrongKDesign/RandomEdge/Window/Defs.lean`; `P = winP A`, `U = winAvg u`, `S = (P U)^j P` (the seed),
`E` the global twirl. Let `L` be a mixture of mass one that maps coarse states with `BellCap` to states with
`D(·‖E·) ≤ ε` (`WinTail`). Then `L S` is close to `E` in every sector `p + p' ≤ k`, for all states and references
(**`win_sector`**). The induction lowers `p` and `p'` together, on the measured error `MapErr`:

* ordinary sectors (`p = 0` or `p' = 0`): `BellCap` is empty, so Pinsker gives `√(ε/2)` (`win_tail_pinsker`);
* sector `(r + 1, r' + 1)`, input without global pairs (`win_qblock`): the seed makes the pair weights on both parts at
  most `η` (`win_seed_weight`), the output of the seed is `2 k² η`-close to a coarse state with `BellCap`
  (`win_coarsen`), and `L` acts on that state; error `√(ε/2) + 4 k² η`;
* input in the paired sector (`win_pblock`): the polar isometry of `eprIso` transports the statement to the sector
  `(r, r')` with a larger reference;
* the coherence between the two blocks after the seed (`win_coherence`) costs `√√(k² η)`
  (`Rqc.Drel_pinch_le_binEntropy_of_le_of_le` with the local pair projector of `A`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Generalities -/

/-- It is enough to bound the error on positive definite states. -/
theorem win_mapErr_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ : ℝ}
    (h : ∀ ρ ∈ Rqc.stateSet ι, ρ.PosDef → ∀ M : Matrix ι ι ℂ, M.PosSemidef → (1 - M).PosSemidef →
      |(M * Λ ρ).trace.re - (M * Λ' ρ).trace.re| ≤ δ) : MapErr Λ Λ' δ := by
  intro ρ hρ M hM hM1
  have hc : ∀ F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, Continuous fun X => (M * F X).trace.re := fun F =>
    Complex.continuous_re.comp
      ((continuous_const.matrix_mul (LinearMap.continuous_of_finiteDimensional F)).matrix_trace)
  exact Rqc.le_of_le_on_posDef (f := fun X => |(M * Λ X).trace.re - (M * Λ' X).trace.re|) (g := fun _ => δ) hρ
    ((hc Λ).sub (hc Λ')).abs.continuousWithinAt continuousWithinAt_const fun σ hσ hpd => h σ hσ hpd M hM hM1

theorem win_trace_pinch {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hPP : P * P = P)
    (X : Matrix ι ι ℂ) : (Rqc.pinch P X).trace = X.trace := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  rw [Rqc.pinch_apply, trace_add, Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_cycle, hQQ, Matrix.sub_mul,
    Matrix.one_mul, trace_sub, add_sub_cancel]

section Sec

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

/-- An effect measured after a mixture of mass one is an effect measured before it. -/
theorem win_effect_dual {a : WinAlg n} (ha : GateMix 1 a) {M : SecM} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    ∃ M' : SecM, M'.PosSemidef ∧ (1 - M').PosSemidef ∧
      ∀ X : SecM, (M * winEv q p p' α a X).trace = (M' * X).trace := by
  obtain ⟨a', ha', hd⟩ := ha.exists_dual
  refine ⟨winEv q p p' α a' M, ha'.posSemidef hM, ?_, fun X => ?_⟩
  · have h1 := ha'.posSemidef (q := q) (p := p) (p' := p') hM1
    rwa [map_sub, ha'.map_one, Complex.ofReal_one, one_smul] at h1
  · rw [trace_mul_comm, hd, trace_mul_comm]

/-- The seed produces coarse states, in every sector. -/
theorem win_seed_coarse' (A : Finset (Fin n)) (u : Edge n → ℝ) (j : ℕ) (ρ : SecM) :
    Coarse A (winEv q p p' α ((winP A * winAvg u) ^ j * winP A) ρ) := by
  rcases j with _ | j
  · rw [pow_zero, one_mul]
    exact win_coarse_P A ρ
  · rw [pow_succ', mul_assoc, mul_assoc, winEv_mul_apply]
    exact win_coarse_P A _

theorem win_haarCE_ev_one {a : WinAlg n} (ha : GateMix 1 a) (X : SecM) :
    haarCE p p' α (winEv q p p' α a X) = haarCE p p' α X := by
  rw [ha.haarCE_ev, Complex.ofReal_one, one_smul]

/-- Pinsker on a coarse state with `BellCap`. -/
theorem win_tail_pinsker {A : Finset (Fin n)} {L : WinAlg n} (hL : GateMix 1 L) {ε : ℝ} (hT : WinTail q k A L ε)
    (hp : p + p' ≤ k) {σ : SecM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hc : Coarse A σ) (hb : BellCap σ)
    {M : SecM} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * winEv q p p' α L σ).trace.re - (M * haarCE p p' α σ).trace.re| ≤ √(ε / 2) := by
  have h1 := hT p p' hp α σ hσ htr hc hb
  have hs : winEv q p p' α L σ ∈ Rqc.stateSet (PReg n q p p' × α) := hL.mem_stateSet ⟨hσ.posSemidef, htr⟩
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have h2 := Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hs (hE.posDef (hL.posDef one_pos hσ))
    (by rw [hE.trace]; exact hs.2) hM hM1
  rw [win_haarCE_ev_one hL] at h1 h2
  exact h2.trans (Real.sqrt_le_sqrt (by linarith))

end Sec

/-! ## The blocks of a mixed sector -/

section Mixed

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "SecW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- Input without global pairs. -/
theorem win_qblock (hq : 2 ≤ q) {u : Edge n → ℝ} {A : Finset (Fin n)} (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict A e → u e = 0) {L : WinAlg n} (hL : GateMix 1 L) {ε : ℝ}
    (hT : WinTail q k A L ε) {j m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card) (hqm : 2 * k ≤ q ^ m) {η : ℝ}
    (hη : (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ≤ η) (hk : (r + 1) + (r' + 1) ≤ k) {ρ : SecW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hP : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {M : SecW} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    |(M * winEv q (r + 1) (r' + 1) α (L * ((winP A * winAvg u) ^ j * winP A)) ρ).trace.re -
      (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ √(ε / 2) + 4 * (k : ℝ) ^ 2 * η := by
  have mP := gateMix_winP A
  have mS : GateMix 1 ((winP A * winAvg u) ^ j * winP A) := ((mP.mul_one' hu.gateMix).pow_one j).mul_one' mP
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hw := fun i i' => win_seed_weight hq hu hs hm hA hA' hρ hP j i i'
  have hc := win_seed_coarse' (q := q) (p := r + 1) (p' := r' + 1) (α := α) A u j ρ
  have hσ := mS.mem_stateSet hρ
  have hE0 := win_haarCE_ev_one (q := q) (p := r + 1) (p' := r' + 1) (α := α) mS ρ
  rw [winEv_mul_apply, ← hE0]
  generalize winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ = σ at hw hc hσ ⊢
  have hpow : ∀ B : Finset (Fin n), m ≤ B.card → 2 * k ≤ q ^ B.card := fun B hB =>
    hqm.trans (Nat.pow_le_pow_right (by omega) hB)
  obtain ⟨σ₀, hpd, htr, hc0, hb0, hcl⟩ := win_coarsen hq hk (hpow A hA) (hpow Aᶜ hA') hσ hc hη0
    (fun i i' => (hw i i').1.trans hη) (fun i i' => (hw i i').2.trans hη)
  have h0 := win_tail_pinsker hL hT hk hpd htr hc0 hb0 hM hM1
  obtain ⟨M₁, h1, h1', e1⟩ := win_effect_dual (q := q) hL hM hM1
  obtain ⟨M₂, h2, h2', e2⟩ := win_effect_dual (q := q) gateMix_winE hM hM1
  have a1 := hcl M₁ h1 h1'
  have a2 := hcl M₂ h2 h2'
  rw [← e1, ← e1] at a1
  rw [← e2, ← e2, winEv_winE] at a2
  rw [abs_le] at a1 a2 h0 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, h0.1, h0.2]

/-- Input in the paired sector: transport to the sector `(r, r')`. -/
theorem win_pblock {a : WinAlg n} {c : ℝ} (ha : GateMix c a) {δ : ℝ}
    (hlow : MapErr (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) a)
      (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) winE) δ)
    {X : SecW} (hX : X.PosSemidef) (h1 : pairProj (n := n) (q := q) r r' α * X = X)
    (h2 : X * pairProj (n := n) (q := q) r r' α = X) {M : SecW} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * winEv q (r + 1) (r' + 1) α a X).trace.re - (M * haarCE (r + 1) (r' + 1) α X).trace.re| ≤
      X.trace.re * δ := by
  have hV := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hJJ : (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ * Rqc.polarIso (eprIso r r' α) = pairProj r r' α :=
    Rqc.conjTranspose_polarIso_mul_polarIso _
  have hid := Rqc.polarIso_mul_conjTranspose_idem (eprIso (n := n) (q := q) r r' α)
  have key : ∀ {b : WinAlg n} {d : ℝ}, GateMix d b → (M * winEv q (r + 1) (r' + 1) α b X).trace =
      (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * M * (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ *
        winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) b (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * X *
          (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ)).trace := by
    intro b d hb
    have e1 : pairProj r r' α * winEv q (r + 1) (r' + 1) α b X = winEv q (r + 1) (r' + 1) α b X := by
      rw [hb.mul_ev hPc, h1]
    have e2 : winEv q (r + 1) (r' + 1) α b X * pairProj r r' α = winEv q (r + 1) (r' + 1) α b X := by
      rw [hb.ev_mul hPc, h2]
    rw [← hb.polarIso hV X]
    conv_lhs => rw [← e2, ← e1, ← hJJ]
    generalize Rqc.polarIso (eprIso (n := n) (q := q) r r' α) = J
    generalize winEv q (r + 1) (r' + 1) α b X = W
    calc (M * (Jᴴ * J * W * (Jᴴ * J))).trace = (M * Jᴴ * J * W * Jᴴ * J).trace := by simp only [Matrix.mul_assoc]
      _ = (J * (M * Jᴴ * J * W * Jᴴ)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have k1 := key ha
  have k2 := key gateMix_winE
  rw [winEv_winE] at k2
  rw [k1, k2]
  have htr : (Rqc.polarIso (eprIso (n := n) (q := q) r r' α) * X *
      (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))ᴴ).trace.re = X.trace.re := by
    have h5 := h1
    rw [← hJJ] at h5
    rw [trace_mul_comm, ← Matrix.mul_assoc]
    exact congrArg (fun Y => Y.trace.re) h5
  refine hlow.of_trace (hX.mul_mul_conjTranspose_same _) htr (hM.mul_mul_conjTranspose_same _) ?_
  have h3 := hM1.mul_mul_conjTranspose_same (Rqc.polarIso (eprIso (n := n) (q := q) r r' α))
  generalize Rqc.polarIso (eprIso (n := n) (q := q) r r' α) = J at hid h3 ⊢
  have hh : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hid, sub_self, sub_zero]
  have h4 := (Rqc.posSemidef_of_proj hh hi).add h3
  have e : 1 - J * Jᴴ + J * (1 - M) * Jᴴ = 1 - J * M * Jᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rwa [e] at h4

/-- Coherence between the paired sector and its complement after the seed. -/
theorem win_coherence (hq : 2 ≤ q) {u : Edge n → ℝ} {A : Finset (Fin n)} (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict A e → u e = 0) {j m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card)
    (hqm : 2 * k ≤ q ^ m) {η : ℝ} (hη : (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ≤ η)
    (hη1 : (k : ℝ) ^ 2 * η ≤ 1 / 2) (hk : (r + 1) + (r' + 1) ≤ k) {ρ : SecW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hpd : ρ.PosDef) {M : SecW} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) :
    |(M * winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ).trace.re -
      (M * winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A)
        (Rqc.pinch (pairProj r r' α) ρ)).trace.re| ≤ √(√((k : ℝ) ^ 2 * η)) := by
  have hq0 : 0 < q := by omega
  have mP := gateMix_winP A
  have mS : GateMix 1 ((winP A * winAvg u) ^ j * winP A) := ((mP.mul_one' hu.gateMix).pow_one j).mul_one' mP
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hτ0 : 0 ≤ (k : ℝ) ^ 2 * η := by positivity
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hB : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card :=
    (Nat.mul_le_mul_left 2 hk).trans (hqm.trans (Nat.pow_le_pow_right hq0 hA))
  have hpairs : 2 * (((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 := by
    have h1 : (((r + 1 : ℕ) : ℝ) + ((r' + 1 : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, h3]
  have hwt := Rqc.weight_le_of_supp (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A) hPh hPP
    (pairProj_mul_localPairProj A α hq0) (localPairProj_mul_pairProj A α hq0) (regionCE_pairProj α A)
    (regionCE_localPairProj A (r + 1) (r' + 1) α) (fun Y => mS.mul_ev hPc Y) (fun Y => mS.ev_mul hPc Y) hτ0
    (fun ρ₀ h₀ hQ => (win_localPair_le hq hB (mS.mem_stateSet h₀).1
      fun i i' => (win_seed_weight hq hu hs hm hA hA' h₀ hQ j i i').1.trans hη).trans
        (mul_le_mul_of_nonneg_right hpairs hη0.le)) hρ
  have hc := win_seed_coarse' (q := q) (p := r + 1) (p' := r' + 1) (α := α) A u j ρ
  have hσ := mS.mem_stateSet hρ
  have hσd := mS.posDef one_pos hpd
  rw [← mS.pinch hPc]
  generalize winEv q (r + 1) (r' + 1) α ((winP A * winAvg u) ^ j * winP A) ρ = σ at hwt hc hσ hσd ⊢
  have hcomm := regionCE_mul_localPairProj (q := q) A (r + 1) (r' + 1) α σ
  rw [hc.1] at hwt hcomm
  have hD := (Rqc.Drel_pinch_le_binEntropy_of_le_of_le hσd hσ.2 hPh hPP (conjTranspose_localPairProj _ _ _ α)
    (localPairProj_mul_self _ _ _ α) (pairProj_mul_localPairProj A α hq0) hcomm hwt hη1).trans
      (Rqc.binEntropy_le_two_sqrt hτ0 (by linarith))
  have htr : (Rqc.pinch (pairProj r r' α) σ).trace.re = 1 := by
    rw [win_trace_pinch hPP]
    exact hσ.2
  exact (Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hσ (Rqc.posDef_pinch hσd hPh) htr hM hM1).trans
    (Real.sqrt_le_sqrt (by linarith))

/-- The induction step from `(r, r')` to `(r + 1, r' + 1)`. -/
theorem win_sector_step (hq : 2 ≤ q) {u : Edge n → ℝ} {A : Finset (Fin n)} (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict A e → u e = 0) {L : WinAlg n} (hL : GateMix 1 L) {ε : ℝ}
    (hT : WinTail q k A L ε) {j m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card) (hqm : 2 * k ≤ q ^ m) {η : ℝ}
    (hη : (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ≤ η) (hη1 : (k : ℝ) ^ 2 * η ≤ 1 / 2)
    (hk : (r + 1) + (r' + 1) ≤ k) {δ : ℝ} (hδ : √(ε / 2) + 4 * (k : ℝ) ^ 2 * η ≤ δ)
    (hlow : MapErr (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) (L * ((winP A * winAvg u) ^ j * winP A)))
      (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) winE) δ) :
    MapErr (winEv q (r + 1) (r' + 1) α (L * ((winP A * winAvg u) ^ j * winP A)))
      (winEv q (r + 1) (r' + 1) α winE) (δ + √(√((k : ℝ) ^ 2 * η))) := by
  refine win_mapErr_of_posDef fun ρ hρ hpd M hM hM1 => ?_
  rw [winEv_winE]
  have mP := gateMix_winP A
  have mS : GateMix 1 ((winP A * winAvg u) ^ j * winP A) := ((mP.mul_one' hu.gateMix).pow_one j).mul_one' mP
  have mΛ := hL.mul_one' mS
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hEZ := haarCE_pinch hPP hPc (pairCentral n q r r' α) ρ
  -- coherence
  obtain ⟨M₁, h1, h1', e1⟩ := win_effect_dual (q := q) hL hM hM1
  have hcoh := win_coherence hq hu hs hm hA hA' hqm hη hη1 hk hρ hpd h1 h1'
  rw [← e1, ← e1, ← winEv_mul_apply, ← winEv_mul_apply] at hcoh
  -- the two blocks
  have hXp := hρ.1.conjTranspose_mul_mul_same (pairProj (n := n) (q := q) r r' α)
  rw [hPh] at hXp
  have hQh : (1 - pairProj (n := n) (q := q) r r' α)ᴴ = 1 - pairProj r r' α := by
    rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - pairProj (n := n) (q := q) r r' α) * (1 - pairProj r r' α) = 1 - pairProj r r' α := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hYp := hρ.1.conjTranspose_mul_mul_same (1 - pairProj (n := n) (q := q) r r' α)
  rw [hQh] at hYp
  have b1 := win_pblock (α := α) mΛ hlow hXp (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP])
    (by rw [Matrix.mul_assoc _ _ (pairProj r r' α), hPP]) hM hM1
  have b2 : |(M * winEv q (r + 1) (r' + 1) α (L * ((winP A * winAvg u) ^ j * winP A))
        ((1 - pairProj r r' α) * ρ * (1 - pairProj r r' α))).trace.re -
      (M * haarCE (r + 1) (r' + 1) α ((1 - pairProj r r' α) * ρ * (1 - pairProj r r' α))).trace.re| ≤
        ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * δ := by
    have hsupp : (1 - pairProj (n := n) (q := q) r r' α) * ((1 - pairProj r r' α) * ρ * (1 - pairProj r r' α)) =
        (1 - pairProj r r' α) * ρ * (1 - pairProj r r' α) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
    generalize (1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α) = Y at hYp hsupp ⊢
    obtain ⟨hre, him⟩ := Complex.le_def.mp hYp.trace_nonneg
    have hre' : 0 ≤ Y.trace.re := by simpa using hre
    rcases hre'.eq_or_lt with h0 | hpos
    · have hY0 : Y = 0 := hYp.trace_eq_zero_iff.mp (Complex.ext (by simp [← h0]) (by simpa using him.symm))
      simp [hY0]
    · have hst : ((Y.trace.re⁻¹ : ℝ) : ℂ) • Y ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
        ⟨hYp.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)), by
          rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']⟩
      have h3 := (win_qblock hq hu hs hL hT hm hA hA' hqm hη hk hst (by rw [Matrix.mul_smul, hsupp]) hM hM1).trans hδ
      simp only [LinearMap.map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h3
      rwa [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h3
  have hwsum : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re +
      ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re = 1 := by
    rw [← Complex.add_re, ← trace_add, ← Rqc.pinch_apply, win_trace_pinch hPP]
    exact hρ.2
  rw [← hEZ]
  rw [Rqc.pinch_apply] at hcoh ⊢
  simp only [map_add, Matrix.mul_add, trace_add, Complex.add_re] at hcoh ⊢
  have hsum : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * δ +
      ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * δ = δ := by
    rw [← add_mul, hwsum, one_mul]
  rw [abs_le] at b1 b2 hcoh ⊢
  constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, hcoh.1, hcoh.2, hsum]

end Mixed

/-! ## The induction -/

/-- **K2.** The seed `(P U)^j P` followed by a mixture `L` with `WinTail` is close to the global twirl in every sector
`p + p' ≤ k`. -/
theorem win_sector (hq : 2 ≤ q) {u : Edge n → ℝ} {A : Finset (Fin n)} (hu : IsProbW u)
    (hs : ∀ e, ¬ IsConflict A e → u e = 0) {L : WinAlg n} (hL : GateMix 1 L) {ε : ℝ} (hε : 0 ≤ ε)
    (hT : WinTail q k A L ε) {j m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card) (hA' : m ≤ Aᶜ.card) (hqm : 2 * k ≤ q ^ m) {η : ℝ}
    (hη : (2 / 5) ^ j + (q : ℝ) ^ 2 / ((q : ℝ) ^ m) ^ 2 ≤ η) (hη1 : (k : ℝ) ^ 2 * η ≤ 1 / 2) :
    WinErr q k (L * ((winP A * winAvg u) ^ j * winP A)) winE
      (√(ε / 2) + 4 * (k : ℝ) ^ 2 * η + k * √(√((k : ℝ) ^ 2 * η))) := by
  have _ := hε
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h4 : 0 ≤ 4 * (k : ℝ) ^ 2 * η := by positivity
  have hs0 : 0 ≤ √(√((k : ℝ) ^ 2 * η)) := Real.sqrt_nonneg _
  have mP := gateMix_winP A
  have mS : GateMix 1 ((winP A * winAvg u) ^ j * winP A) := ((mP.mul_one' hu.gateMix).pow_one j).mul_one' mP
  have hord : ∀ p p' : ℕ, p = 0 ∨ p' = 0 → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      MapErr (winEv q p p' α (L * ((winP A * winAvg u) ^ j * winP A))) (winEv q p p' α winE) (√(ε / 2)) := by
    intro p p' h0 hp α _ _
    refine win_mapErr_of_posDef fun ρ hρ hpd M hM hM1 => ?_
    rw [winEv_winE, winEv_mul_apply, ← win_haarCE_ev_one mS ρ]
    exact win_tail_pinsker hL hT hp (mS.posDef one_pos hpd) (mS.mem_stateSet hρ).2 (win_seed_coarse' A u j ρ)
      (bellCap_of_ordinary h0 _) hM hM1
  have key : ∀ p p' : ℕ, p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      MapErr (winEv q p p' α (L * ((winP A * winAvg u) ^ j * winP A))) (winEv q p p' α winE)
        (√(ε / 2) + 4 * (k : ℝ) ^ 2 * η + p * √(√((k : ℝ) ^ 2 * η))) := by
    intro p
    induction p with
    | zero =>
      intro p' hp α _ _
      exact (hord 0 p' (Or.inl rfl) hp α).mono (by push_cast; linarith)
    | succ r ih =>
      intro p' hp α _ _
      rcases p' with _ | r'
      · refine (hord (r + 1) 0 (Or.inr rfl) hp α).mono ?_
        have : 0 ≤ ((r + 1 : ℕ) : ℝ) * √(√((k : ℝ) ^ 2 * η)) := by positivity
        linarith
      · have h5 : 0 ≤ (r : ℝ) * √(√((k : ℝ) ^ 2 * η)) := by positivity
        refine (win_sector_step hq hu hs hL hT hm hA hA' hqm hη hη1 hp (by linarith) (ih r' (by omega) _)).mono
          (le_of_eq ?_)
        push_cast
        ring
  intro p p' hp α _ _
  refine (key p p' hp α).mono ?_
  have h6 : (p : ℝ) ≤ k := by exact_mod_cast (by omega : p ≤ k)
  have := mul_le_mul_of_nonneg_right h6 hs0
  linarith

end StrongKDesign

end
