import Designs.TwoCopies.WeightFunction.MovingWeights
import Designs.TwoCopies.VoterReduction.ReductionProof

/-!
# Theorem W: windows on every graph

The potential `F(V)` is `0` at the empty set and otherwise the smallest value, over the centres `o`, of the relative
weight `D_o(V)/Ω_o` of the inactive sites (`Moving.pot`, with the sites as vertices). Gates on edges of `G` do not
increase it in expectation, and a block that fires every edge of `G` multiplies it by at most
`1 - (q² - λ)/((q² + λ) Ω)` (`Moving.window_le`), hence by at most `1 - ρ` with the constant `ρ = rhoW` of
`Designs/Model/TwoQueries/WeightStatement.lean`. Since `F ≤ 1 - 1/Ω`, and `Ω λ^{diam} F` is at least the number of
inactive sites, both `alpha` and the expected number of inactive sites are at most `Ω² λ^{diam} (1 - ρ)^R`.

## Main results

* `theoremW : TheoremW`.
* `WProof.ex_inactive_windows`: the same bound for `5/3` times the expected number of inactive sites, the quantity in
  the influence criterion.
* `theoremWTau : TheoremWTau` (with `omegaDegree` and Theorem 2).
-/

open Finset

noncomputable section

namespace StrongDesign.WProof

open StrongDesign.Coins StrongDesign.Moving

variable {n : ℕ}

/-- The potential with the sites as vertices. -/
def siteF (G : SimpleGraph (Fin n)) (lam : ℝ) : Finset (Fin n) → ℝ := pot G lam fun D => D

section

variable {q : ℕ} {G : SimpleGraph (Fin n)} {lam Ω : ℝ}

theorem siteF_nonneg (hl0 : 0 < lam) (V : Finset (Fin n)) : 0 ≤ siteF G lam V := pot_nonneg hl0 V

theorem siteF_le (hl0 : 0 < lam) (hΩ1 : 1 ≤ Ω) (hΩ : ∀ o, volW G lam o ≤ Ω) (V : Finset (Fin n)) :
    siteF G lam V ≤ 1 - 1 / Ω := by
  by_cases hV : V = ∅
  · rw [hV, siteF, pot_empty, sub_nonneg]
    exact (div_le_one (by linarith only [hΩ1])).2 hΩ1
  · rw [siteF, pot_of_ne hV]
    exact relW_le_of_nonempty hl0 hΩ (nonempty_iff_ne_empty.2 hV)

/-- The number of inactive sites is at most `Ω λ^{diam} F`. -/
theorem inactive_le_siteF (hG : G.Connected) (hl : 1 ≤ lam) (hΩ1 : 1 ≤ Ω) (hΩ : ∀ o, volW G lam o ≤ Ω)
    (V : Finset (Fin n)) : inactive V ≤ Ω * lam ^ G.diam * siteF G lam V := by
  have hl0 : 0 < lam := by linarith only [hl]
  by_cases hA : Absorbed V
  · rw [inactive_of_absorbed hA]
    exact mul_nonneg (by positivity) (siteF_nonneg hl0 V)
  have hV : V ≠ ∅ := fun h => hA (Or.inl h)
  have : Nonempty (Fin n) := ⟨(nonempty_iff_ne_empty.2 hV).choose⟩
  obtain ⟨o, -, he⟩ := exists_isMin G lam V
  have hv := lt_of_lt_of_le one_pos (one_le_volW G hl0 o)
  rw [inactive_eq_card_compl hA, siteF, pot_of_ne hV, he]
  refine (card_compl_le_defW hG hl o V).trans ?_
  have h1 : defW G lam o V ≤ Ω * (defW G lam o V / volW G lam o) := by
    rw [mul_div_assoc', le_div_iff₀ hv, mul_comm Ω]
    exact mul_le_mul_of_nonneg_left (hΩ o) (defW_nonneg G hl0 o V)
  calc lam ^ G.diam * defW G lam o V ≤ lam ^ G.diam * (Ω * (defW G lam o V / volW G lam o)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Ω * lam ^ G.diam * (defW G lam o V / volW G lam o) := by ring

/-- `5/3` times the number of inactive sites, once the potential has decreased by the factor `η`. -/
theorem five_thirds_le (hl : 1 ≤ lam) (hΩ1 : 1 ≤ Ω) {η : ℝ} (hη : 0 ≤ η) (d : ℕ) :
    5 / 3 * (Ω * lam ^ d * (η * (1 - 1 / Ω))) ≤ Ω ^ 2 * lam ^ d * η := by
  have hΩ0 : 0 < Ω := by linarith only [hΩ1]
  have e : 5 / 3 * (Ω * lam ^ d * (η * (1 - 1 / Ω))) = 5 / 3 * (Ω - 1) * (lam ^ d * η) := by field_simp
  have h1 : 5 / 3 * (Ω - 1) ≤ Ω ^ 2 := by nlinarith only [sq_nonneg (6 * Ω - 5)]
  have h2 : 0 ≤ lam ^ d * η := mul_nonneg (pow_nonneg (by linarith only [hl]) d) hη
  rw [e, mul_assoc (Ω ^ 2)]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- Gates on edges of `G` do not increase `E F`. -/
theorem ex_siteF_le (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) {W : List (Edge n)}
    (hW : ∀ e ∈ W, G.Adj e.1.1 e.1.2) (V : Finset (Fin n)) : ex q W V (siteF G lam) ≤ siteF G lam V := by
  by_cases hV : V = ∅
  · rw [ex_of_absorbed q W (Or.inl hV)]
  have : Nonempty (Fin n) := ⟨(nonempty_iff_ne_empty.2 hV).choose⟩
  have h := pot_contract (G := G) (st := fun D => D) (q := q) (B := W) (η := 1) (by linarith only [hl] : 0 < lam) hV
    fun o _ => by
      have h1 := list_le (o := o) (st := fun D => D) hG hl hlq.le (coefP_le_one q) (one_sub_coefP_mul q) W
        (fun e _ => fires_gate e) hW V
      rwa [List.flatMap_singleton', ← one_mul (defW G lam o V)] at h1
  rwa [one_mul] at h

/-- One block firing every edge of `G` multiplies `E F` by at most `1 - κ`, `κ = (q² - λ)/((q² + λ) Ω)`. -/
theorem ex_siteF_block (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ1 : 1 ≤ Ω)
    (hΩ : ∀ o, volW G lam o ≤ Ω) {B : List (Edge n)} (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2) (hcov : CoversG G B)
    (V : Finset (Fin n)) : ex q B V (siteF G lam) ≤
      (1 - ((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω)) * siteF G lam V := by
  by_cases hV : V = ∅
  · rw [ex_of_absorbed q B (Or.inl hV), hV, siteF, pot_empty, mul_zero]
  have hne := nonempty_iff_ne_empty.2 hV
  have : Nonempty (Fin n) := ⟨hne.choose⟩
  obtain ⟨h1, h2, h3, h4⟩ := rate_le hl hlq.le hΩ hΩ1
  refine pot_contract (G := G) (st := fun D => D) (by linarith only [hl] : 0 < lam) hV fun o ho => ?_
  have h := window_le (st := fun D => D) hG hl (by positivity) h1 h2 h3 h4 (coefP_le_one q) (one_sub_coefP_mul q) B
    (fun e _ => fires_gate e) hB hcov hne ho
  rwa [List.flatMap_singleton'] at h

end

/-! ## Windows whose gates satisfy a predicate -/

theorem ex_flatA {q : ℕ} {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η) {A : Edge n → Prop}
    {P : List (Edge n) → Prop}
    (hW : ∀ (W : List (Edge n)), (∀ e ∈ W, A e) → ∀ V : Finset (Fin n), ex q W V g ≤ g V)
    (hB : ∀ B, P B → (∀ e ∈ B, A e) → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V)
    (Z : List (List (Edge n) × List (Edge n))) (hZ : ∀ p ∈ Z, P p.1)
    (hZA : ∀ e ∈ flat Z, A e) (V : Finset (Fin n)) :
    ex q (flat Z) V g ≤ η ^ Z.length * g V := by
  induction Z generalizing V with
  | nil => simp [flat]
  | cons p Z ih =>
    have hZ' : ∀ p' ∈ Z, P p'.1 := fun p' hp' => hZ p' (List.mem_cons_of_mem _ hp')
    have hflat : flat (p :: Z) = p.1 ++ (p.2 ++ flat Z) := by simp [flat]
    rw [hflat] at hZA
    rw [hflat, ex_append]
    have hA1 : ∀ e ∈ p.1, A e := fun e he => hZA e (List.mem_append_left _ he)
    have hA2 : ∀ e ∈ p.2, A e := fun e he => hZA e (List.mem_append_right _ (List.mem_append_left _ he))
    have hA3 : ∀ e ∈ flat Z, A e := fun e he =>
      hZA e (List.mem_append_right _ (List.mem_append_right _ he))
    have h1 : ∀ V', ex q (p.2 ++ flat Z) V' g ≤ η ^ Z.length * g V' := by
      intro V'
      rw [ex_append]
      calc ex q p.2 V' (fun V'' => ex q (flat Z) V'' g)
          ≤ ex q p.2 V' (fun V'' => η ^ Z.length * g V'') := ex_mono q _ _ fun D => ih hZ' hA3 D
        _ = η ^ Z.length * ex q p.2 V' g := ex_smul q _ _ _ _
        _ ≤ η ^ Z.length * g V' := mul_le_mul_of_nonneg_left (hW _ hA2 _) (pow_nonneg hη _)
    calc ex q p.1 V (fun V' => ex q (p.2 ++ flat Z) V' g)
        ≤ ex q p.1 V (fun V' => η ^ Z.length * g V') := ex_mono q _ _ h1
      _ = η ^ Z.length * ex q p.1 V g := ex_smul q _ _ _ _
      _ ≤ η ^ Z.length * (η * g V) :=
          mul_le_mul_of_nonneg_left (hB _ (hZ p (by simp)) hA1 _) (pow_nonneg hη _)
      _ = η ^ (p :: Z).length * g V := by rw [List.length_cons]; ring

/-- `ex_windows` when only lists of gates satisfying `A` need to be controlled. -/
theorem ex_windowsA {q L R : ℕ} {S : Fin L → Edge n} {P : List (Edge n) → Prop} {A : Edge n → Prop}
    (hS : HasWindows S R P) (hSA : ∀ i, A (S i)) {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ (W : List (Edge n)), (∀ e ∈ W, A e) → ∀ V : Finset (Fin n), ex q W V g ≤ g V)
    (hB : ∀ B, P B → (∀ e ∈ B, A e) → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V) (V : Finset (Fin n)) :
    ex q (List.ofFn S) V g ≤ η ^ R * g V := by
  have hall : ∀ e ∈ List.ofFn S, A e := fun e he => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact hSA i
  obtain ⟨W, Bw, hP, hS⟩ := hS
  set Z : List (List (Edge n) × List (Edge n)) := List.ofFn fun k : Fin R => (Bw k, W k.succ) with hZ
  have hflat : (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten = flat Z := by
    simp only [flat, hZ, List.map_ofFn]; rfl
  have hlen : Z.length = R := by simp [hZ]
  have hZP : ∀ p ∈ Z, P p.1 := by
    intro p hp
    simp only [hZ, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hP k
  rw [hS, hflat] at hall
  have hA0 : ∀ e ∈ W 0, A e := fun e he => hall e (List.mem_append_left _ he)
  have hAZ : ∀ e ∈ flat Z, A e := fun e he => hall e (List.mem_append_right _ he)
  rw [hS, hflat, ex_append]
  calc ex q (W 0) V (fun V' => ex q (flat Z) V' g)
      ≤ ex q (W 0) V (fun V' => η ^ R * g V') :=
        ex_mono q _ _ fun D => by have := ex_flatA hη hW hB Z hZP hAZ D; rwa [hlen] at this
    _ = η ^ R * ex q (W 0) V g := ex_smul q _ _ _ _
    _ ≤ η ^ R * g V := mul_le_mul_of_nonneg_left (hW _ hA0 _) (pow_nonneg hη _)

/-! ## Graph facts -/

theorem exists_adj {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hG : G.Connected) (k : Fin n) :
    ∃ w, G.Adj k w := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ k := by
    by_cases h0 : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨p⟩ := hG.preconnected k v
  cases p with
  | nil => exact absurd rfl hv.symm
  | cons hadj _ => exact ⟨_, hadj⟩

theorem one_le_Δ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected) {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) : 1 ≤ Δ := by
  obtain ⟨w, hw⟩ := exists_adj hn hG ⟨0, by omega⟩
  have : 0 < G.degree ⟨0, by omega⟩ :=
    Finset.card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw⟩
  exact this.trans_le (hdeg _)

theorem rhoW_le_one {q : ℕ} {lam : ℝ} {Δ : ℕ} {Ω : ℝ} (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ : 1 ≤ Ω)
    (hΔ : 1 ≤ Δ) : rhoW q lam Δ Ω ≤ 1 := by
  have hc := cU_lt_one q lam hlq
  have hc0 := cU_pos q lam hlq
  have hm := m0U_pos q lam hlq
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold rhoW
  rw [div_le_one (by positivity)]
  have h1 : 1 ≤ 4 * lam * Δ * Ω ^ 2 := by
    have : 1 ≤ Ω ^ 2 := one_le_pow₀ hΩ
    have : 1 ≤ lam * Δ := one_le_mul_of_one_le_of_one_le hl hΔ'
    nlinarith
  have h2 : cU q lam * (m0U q lam + 1) ≤ 1 * (m0U q lam + Ω) := by nlinarith
  nlinarith

/-- The constant `ρ` of Theorem W is at most `(q² - λ)/((q² + λ) Ω)`. -/
theorem rhoW_le_rate {q : ℕ} {lam : ℝ} {Δ : ℕ} {Ω : ℝ} (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ : 1 ≤ Ω)
    (hΔ : 1 ≤ Δ) : rhoW q lam Δ Ω ≤ ((q : ℝ) ^ 2 - lam) / (((q : ℝ) ^ 2 + lam) * Ω) := by
  have hc0 := cU_pos q lam hlq
  have hm := m0U_pos q lam hlq
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΩ0 : 0 < Ω := by linarith only [hΩ]
  have h1 : Ω ≤ 4 * lam * Δ * Ω ^ 2 := by
    have h2 : 1 ≤ lam * Δ := one_le_mul_of_one_le_of_one_le hl hΔ'
    nlinarith only [h2, hΩ, mul_nonneg (sub_nonneg.2 h2) (sq_nonneg Ω)]
  have h3 : rhoW q lam Δ Ω ≤ cU q lam / Ω := by
    unfold rhoW
    rw [div_le_div_iff₀ (by positivity) hΩ0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [mul_comm]
    exact mul_le_mul h1 (by linarith only [hΩ]) (by positivity) (by positivity)
  refine h3.trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (cU_le_rate q lam hl hlq) hΩ0.le

end StrongDesign.WProof

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WProof

/-- `R` blocks that each fire every edge multiply `E F` by `(1 − ρ)^R`; for the expected number of inactive sites. -/
theorem WProof.ex_inactive_windows {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {lam Ω : ℝ}
    {L R : ℕ} (S : Fin L → Edge n) (V : Finset (Fin n)) (hn : 2 ≤ n) (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hl : 1 ≤ lam) (hlq : lam < (q : ℝ) ^ 2) (hΩ : ∀ o, volW G lam o ≤ Ω)
    (hSadj : ∀ i, G.Adj (S i).1.1 (S i).1.2) (hW : HasWindows S R (CoversG G)) :
    5 / 3 * ex q (List.ofFn S) V inactive ≤ Ω ^ 2 * lam ^ G.diam * (1 - rhoW q lam Δ Ω) ^ R := by
  have hl0 : 0 < lam := by linarith only [hl]
  have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
  have hΔ := one_le_Δ hn hG hdeg
  have hη : 0 ≤ 1 - rhoW q lam Δ Ω := sub_nonneg.2 (rhoW_le_one hl hlq hΩ1 hΔ)
  have hwin := ex_windowsA (q := q) (g := siteF G lam) (A := fun e => G.Adj e.1.1 e.1.2) hW hSadj hη
    (fun W hW' V' => ex_siteF_le hG hl hlq hW' V')
    (fun B hcov hB V' => (ex_siteF_block hG hl hlq hΩ1 hΩ hB hcov V').trans
      (mul_le_mul_of_nonneg_right (by linarith only [rhoW_le_rate (Δ := Δ) hl hlq hΩ1 hΔ]) (siteF_nonneg hl0 V'))) V
  have h1 := hwin.trans (mul_le_mul_of_nonneg_left (siteF_le hl0 hΩ1 hΩ V) (pow_nonneg hη R))
  have h2 := ex_mono q (List.ofFn S) V (inactive_le_siteF hG hl hΩ1 hΩ)
  rw [ex_smul] at h2
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) (by norm_num)).trans ?_
  exact five_thirds_le hl hΩ1 (pow_nonneg hη R) G.diam

/-- Theorem W: `alpha(S, V) ≤ Ω² λ^{diam} (1 − ρ)^R`. -/
theorem theoremW : TheoremW := by
  intro n q G _ Δ lam Ω L R S V _ hn hG hdeg hl hlq hΩ hSadj hW
  rw [alphaFrom_eq_ex]
  have h1 := ex_mono q (List.ofFn S) V notAbs_le_inactive
  have h2 := ex_nonneg q (List.ofFn S) V inactive_nonneg
  linarith only [h1, h2, WProof.ex_inactive_windows (q := q) S V hn hG hdeg hl hlq hΩ hSadj hW]

namespace WProof

variable {n : ℕ}

theorem coversG_reverse {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : CoversG G B) :
    CoversG G B.reverse := fun x y hxy => by
  obtain ⟨e, he, hs⟩ := h x y hxy
  exact ⟨e, List.mem_reverse.2 he, hs⟩

theorem hasWindows_rev {G : SimpleGraph (Fin n)} {L R : ℕ} (S : Fin L → Edge n)
    (h : HasWindows S R (CoversG G)) : HasWindows (rev S) R (CoversG G) := by
  have h1 : Grid.HW (List.ofFn S) R (CoversG G) := h
  have h2 := Grid.HW_reverse (fun B hB => coversG_reverse hB) R _ h1
  have h3 : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
  show Grid.HW (List.ofFn (rev S)) R (CoversG G)
  rw [h3]; exact h2

theorem everyTouched_of {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hG : G.Connected) {L R : ℕ}
    (S : Fin L → Edge n) (hR : 1 ≤ R) (h : HasWindows S R (CoversG G)) : EveryTouched S := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  intro k
  obtain ⟨w, hw⟩ := exists_adj hn hG k
  obtain ⟨e, he, hs⟩ := hP ⟨0, hR⟩ k w hw
  have hk : k = e.1.1 ∨ k = e.1.2 := by
    have : k ∈ edgeSym e := by rw [hs]; exact Sym2.mem_mk_left _ _
    simpa [edgeSym] using this
  have hmem : e ∈ List.ofFn S := by
    rw [hS]
    refine List.mem_append_right _ (List.mem_flatten.2 ⟨Bw ⟨0, hR⟩ ++ W (Fin.succ ⟨0, hR⟩), ?_, ?_⟩)
    · exact List.mem_ofFn.2 ⟨⟨0, hR⟩, rfl⟩
    · exact List.mem_append_left _ he
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmem
  exact ⟨i, by rw [hi]; exact hk.imp Eq.symm Eq.symm⟩

/-- The `τ` bound for one schedule. -/
theorem tau_le {n q : ℕ} [NeZero q] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {lam ε : ℝ}
    {L R : ℕ} (S : Fin L → Edge n) (hq : 2 ≤ q) (hn : 2 ≤ n) (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hl : 1 ≤ lam) (hlt : (Δ : ℝ) - 1 < lam) (hlq : lam < (q : ℝ) ^ 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hSadj : ∀ i, G.Adj (S i).1.1 (S i).1.2) (hW : HasWindows S R (CoversG G))
    (hR : (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        rhoW q lam Δ (omegaDeg lam Δ) ≤ R) :
    tau (q := q) S ≤ ε := by
  set Ω := omegaDeg lam Δ with hΩdef
  have hl0 : 0 < lam := by linarith
  have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hdeg hlt hl
  have hΔ := one_le_Δ hn hG hdeg
  have hΩ1 : 1 < Ω := (one_lt_volW G hl0 hn ⟨0, by omega⟩).trans_le (hΩ _)
  have hρ0 : 0 < rhoW q lam Δ Ω := by
    have := cU_pos q lam hlq
    have := m0U_pos q lam hlq
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    unfold rhoW
    have : (0 : ℝ) < Ω := by linarith
    positivity
  set ρ := rhoW q lam Δ Ω with hρ
  set num := G.diam * Real.log lam + 2 * Real.log Ω + Real.log (n / ε) with hnum
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : 1 < (n : ℝ) / ε := by
    rw [lt_div_iff₀ hε]; linarith
  have hnum0 : 0 < num := by
    have a1 : 0 ≤ (G.diam : ℝ) * Real.log lam := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hl)
    have a2 : 0 < Real.log Ω := Real.log_pos hΩ1
    have a3 : 0 < Real.log (n / ε) := Real.log_pos hnε
    linarith
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) < R := (div_pos hnum0 hρ0).trans_le hR
    exact_mod_cast this
  have hρR : num ≤ ρ * R := by
    rw [div_le_iff₀ hρ0] at hR; linarith
  have hT := everyTouched_of hn hG S hR1 hW
  have ht := (theorem2 n q hq hn L S hT).2.1
  set K := Ω ^ 2 * lam ^ G.diam with hK
  have hK0 : 0 < K := by positivity
  have hA : ∀ y, alphaAt q S y ≤ K * (1 - ρ) ^ R := fun y => by
    rw [alphaAt_eq_alphaFrom]
    exact theoremW n q G Δ lam Ω L R S {y} hq hn hG hdeg hl hlq hΩ hSadj hW
  have hρ1 := rhoW_le_one (q := q) hl hlq hΩ1.le hΔ
  have hpow : (1 - ρ) ^ R ≤ Real.exp (-(ρ * R)) := by
    calc (1 - ρ) ^ R ≤ Real.exp (-ρ) ^ R :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ρ) R
      _ = Real.exp (-(ρ * R)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog : Real.log (n * K / ε) = num := by
    have e1 : (n : ℝ) * K / ε = Ω ^ 2 * lam ^ G.diam * (n / ε) := by rw [hK]; ring
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hnum]
    push_cast
    ring
  have hexp : (n : ℝ) * K / ε = Real.exp num := by
    rw [← hlog, Real.exp_log (by positivity)]
  refine ht.trans ?_
  calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin n, K * (1 - ρ) ^ R := Finset.sum_le_sum fun y _ => hA y
    _ = n * K * (1 - ρ) ^ R := by simp [Finset.sum_const]; ring
    _ ≤ n * K * Real.exp (-(ρ * R)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ε * (n * K / ε) * Real.exp (-(ρ * R)) := by field_simp
    _ = ε * Real.exp (num - ρ * R) := by rw [hexp, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [Real.exp_le_one_iff]; linarith
    _ = ε := mul_one ε

end WProof

/-- Theorem W, explicit form: `τ(S) ≤ ε` and `τ(S^rev) ≤ ε`. -/
theorem theoremWTau : TheoremWTau := by
  intro n q _ G _ Δ lam ε L R S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR
  exact ⟨WProof.tau_le S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR,
    WProof.tau_le (rev S) hq hn hG hdeg hl hlt hlq hε hε1 (fun i => hSadj _)
      (WProof.hasWindows_rev S hW) hR⟩

end StrongDesign
