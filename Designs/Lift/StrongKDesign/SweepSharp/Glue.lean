import StrongKDesign.BlockMiddle.GlueChain
import StrongKDesign.Tools.BellDefect.BlockGlue

/-!
# The overlapping-block chain with an absolute constant

For `n` sites in an order `v` and the interval blocks `[s M, ivHi n M s)`, `s < ivN n M`, with
`896 k² ≤ q^M` (e.g. `pfW q k ≤ M`, so `M = O(log k)`), every positive definite state `ρ` of trace one satisfies

  `D(ρ‖F_V ρ) ≤ 2 Σ_s D(ρ‖F_{block s} ρ)`,

with a constant independent of `k`, `M`, `n` and the number of blocks. `F` is the independent twirl
(`p + p' ≤ k`), or the Haar twirl in the ordinary sectors.

With `a_s = D(ρ‖F_{[0, ivHi s)} ρ)` and `d_s` the defect of block `s`, gluing the prefix and block `s` at the state
`F_{[0, s M)} ρ` gives, with `η = 112 k²/q^M ≤ 1/8` and `b_s = a_s − a_{s−1}`,
`b_s + b_{s−1} ≤ (1 + η)(b_{s−1} + d_s)`, hence `b_s ≤ η b_{s−1} + (1 + η) d_s`, and the sum telescopes with no
compounding.

## Main results

* `chain_recursion_le`: the recursion on reals;
* `Drel_univ_le_chain_mul_sum_blocks`: the chain for any family of conditional expectations indexed by site sets with
  absorption, commutation on disjoint sets and the two-block gluing;
* `Drel_latIndepCE_pathSitesV_prefix_glue`: the two-block gluing for the independent twirl;
* **`Drel_latIndepCE_univ_le_two_mul_blocks`**: the chain for the independent twirl;
* **`Drel_regionCE_univ_le_two_mul_blocks`**: the chain for the Haar twirl, ordinary sectors;
* **`Drel_haarCE_le_two_mul_blocks`**: the global Haar twirl against the independent twirls of the blocks
  (all sectors with `p + p' ≤ k`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## The recursion -/

/-- Let `0 ≤ a 0 = d 0`, `a` increasing, `g s ≥ 0`, `g (s + 2) = a s`, and for `1 ≤ s < N`
`a s − g s ≤ (1 + η)((a (s − 1) − g s) + d s)` with `0 ≤ η < 1`. Then
`a (N − 1) ≤ (1 + η)/(1 − η) · Σ_{s < N} d s`. -/
theorem chain_recursion_le {N : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {a g d : ℕ → ℝ} (hN : 1 ≤ N)
    (h0 : a 0 = d 0) (ha0 : 0 ≤ a 0) (hg1 : 0 ≤ g 1) (hg : ∀ s, s + 2 < N → g (s + 2) = a s)
    (hmono : ∀ s, s + 1 < N → a s ≤ a (s + 1))
    (hstep : ∀ s, 1 ≤ s → s < N → a s - g s ≤ (1 + η) * (a (s - 1) - g s + d s)) :
    a (N - 1) ≤ (1 + η) / (1 - η) * ∑ s ∈ Finset.range N, d s := by
  have inv : ∀ m, m + 1 < N → a (m + 1) - η * a m ≤ (1 + η) * ∑ s ∈ Finset.range (m + 2), d s := by
    intro m
    induction m with
    | zero =>
      intro h
      have h1 := hstep 1 le_rfl h
      rw [Nat.sub_self] at h1
      rw [Finset.sum_range_succ, Finset.sum_range_one, ← h0]
      have := mul_nonneg hη0 hg1
      have := mul_nonneg hη0 ha0
      simp only [zero_add] at *
      linarith
    | succ m ih =>
      intro h
      have h1 := hstep (m + 2) (by omega) h
      rw [show m + 2 - 1 = m + 1 by omega, hg m h] at h1
      have h2 := ih (by omega)
      rw [show m + 1 + 2 = m + 2 + 1 by omega, Finset.sum_range_succ _ (m + 2),
        show m + 1 + 1 = m + 2 by omega]
      linarith
  have hfac : 1 ≤ (1 + η) / (1 - η) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases m with _ | m
  · rw [Finset.sum_range_one, ← h0]
    exact le_mul_of_one_le_left ha0 hfac
  · have h1 := inv m (by omega)
    have h2 := mul_le_mul_of_nonneg_left (hmono m (by omega)) hη0
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith

/-! ## The chain for an abstract family of twirls -/

section Abstract

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}

/-- **The block chain.** Let `F S` be conditional expectations with `F_B F_L = F_L = F_L F_B` for `B ⊆ L`, commuting
on disjoint sets, and glued on overlaps of `M` positions of `v`:
`D(τ‖F_{[0,c)}τ) ≤ (1 + η)(D(τ‖F_{[0,s+M)}τ) + D(τ‖F_{[s,c)}τ))`. Then
`D(ρ‖F_V ρ) ≤ (1 + η)/(1 − η) · Σ_{s < ivN n M} D(ρ‖F_{[s M, ivHi s)} ρ)`. -/
theorem Drel_univ_le_chain_mul_sum_blocks (hF : ∀ S, IsCondExp (F S))
    (hfix : ∀ B L : Finset (Fin n), B ⊆ L → ∀ X, F B (F L X) = F L X)
    (habs : ∀ B L : Finset (Fin n), B ⊆ L → ∀ X, F L (F B X) = F L X)
    (hcomm : ∀ A B : Finset (Fin n), Disjoint A B → ∀ X, F A (F B X) = F B (F A X))
    (v : Fin n ≃ Fin n) {M : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hglue : ∀ s c, s + M ≤ c → c ≤ n → ∀ τ : Matrix ι ι ℂ, τ.PosDef → τ.trace.re = 1 →
      Rqc.Drel τ (F (pathSitesV v 0 c) τ) ≤ (1 + η) *
        (Rqc.Drel τ (F (pathSitesV v 0 (s + M)) τ) + Rqc.Drel τ (F (pathSitesV v s c) τ)))
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (F Finset.univ ρ) ≤ (1 + η) / (1 - η) *
      ∑ s ∈ Finset.range (ivN n M), Rqc.Drel ρ (F (pathSitesV v (ivLo M s) (ivHi n M s)) ρ) := by
  have h1N := one_le_ivN hM hn
  have hnn : ∀ S, 0 ≤ Rqc.Drel ρ (F S ρ) := fun S =>
    Rqc.Drel_nonneg hρ.posSemidef ((hF S).posDef hρ) htr (by rw [(hF S).trace]; exact htr)
  -- the chain rule at the state `F_B ρ`, `B ⊆ L`
  have hchain : ∀ B L : Finset (Fin n), B ⊆ L →
      Rqc.Drel ρ (F L ρ) = Rqc.Drel ρ (F B ρ) + Rqc.Drel (F B ρ) (F L (F B ρ)) := by
    intro B L h
    have := (hF B).Drel_chain' ρ (F L ρ)
    rw [hfix B L h] at this
    rw [habs B L h]
    exact this
  set a : ℕ → ℝ := fun s => Rqc.Drel ρ (F (pathSitesV v 0 (ivHi n M s)) ρ) with ha
  have hfull : a (ivN n M - 1) = Rqc.Drel ρ (F Finset.univ ρ) := by
    simp only [ha]
    rw [ivHi_of_last (by omega), pathSitesV_zero_full]
  rw [← hfull]
  have hprev : ∀ s, s + 1 < ivN n M → ivHi n M s = (s + 2) * M := fun s hs =>
    ivHi_of_not_last (by omega)
  refine chain_recursion_le (g := fun s => Rqc.Drel ρ (F (pathSitesV v 0 (s * M)) ρ)) hη0 hη1 h1N ?_
    (hnn _) (hnn _) ?_ ?_ ?_
  · simp only [ha, ivLo, zero_mul]
  · intro s hs
    simp only [ha]
    rw [hprev s (by omega)]
  · intro s hs
    simp only [ha]
    have hsub : pathSitesV v 0 (ivHi n M s) ⊆ pathSitesV v 0 (ivHi n M (s + 1)) := by
      refine pathSitesV_subset v le_rfl ?_
      rw [hprev s hs]
      have h2 := two_mul_le_ivHi_sub_ivLo hM hn hs
      unfold ivLo at h2
      have e : (s + 2) * M ≤ (s + 1) * M + 2 * M := by
        rw [show (s + 1) * M + 2 * M = (s + 2) * M + M by ring]; omega
      omega
    have h := hchain _ _ hsub
    have hGpd := (hF (pathSitesV v 0 (ivHi n M s))).posDef hρ
    have htrG : (F (pathSitesV v 0 (ivHi n M s)) ρ).trace.re = 1 := by rw [(hF _).trace]; exact htr
    have h0 := Rqc.Drel_nonneg hGpd.posSemidef ((hF (pathSitesV v 0 (ivHi n M (s + 1)))).posDef hGpd) htrG
      (by rw [(hF _).trace]; exact htrG)
    linarith
  · intro s hs1 hs
    simp only [ha]
    have hlast : ivHi n M (s - 1) = s * M + M := by
      rw [hprev (s - 1) (by omega), show s - 1 + 2 = s + 1 by omega, add_mul, one_mul]
    have h2 := two_mul_le_ivHi_sub_ivLo hM hn hs
    have h3 := ivHi_le hM hn hs
    unfold ivLo at h2
    have hsMc : s * M + M ≤ ivHi n M s := by omega
    set c := ivHi n M s with hc
    set G := pathSitesV v 0 (s * M) with hG
    have hGpd := (hF G).posDef hρ
    have htrG : (F G ρ).trace.re = 1 := by rw [(hF G).trace]; exact htr
    have hg := hglue (s * M) c hsMc h3 (F G ρ) hGpd htrG
    have e1 := hchain G (pathSitesV v 0 c) (pathSitesV_subset v le_rfl (by omega))
    have e2 := hchain G (pathSitesV v 0 (s * M + M)) (pathSitesV_subset v le_rfl (by omega))
    have hW : Rqc.Drel (F G ρ) (F (pathSitesV v (s * M) c) (F G ρ)) ≤
        Rqc.Drel ρ (F (pathSitesV v (s * M) c) ρ) := by
      rw [hcomm _ G (disjoint_pathSitesV_pathSitesV v le_rfl).symm]
      exact (hF G).Drel_le hρ ((hF _).posDef hρ)
    rw [hlast, ivLo, e1, e2, add_sub_cancel_left, add_sub_cancel_left]
    exact hg.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) (by linarith))

end Abstract

/-! ## The independent twirl and the Haar twirl -/

section Twirls

variable {n q k : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Two-block gluing for the independent twirl**: for `s + w ≤ c ≤ n`, `896 k² ≤ q^w`, `p + p' ≤ k`,
`D(ρ‖F_{[0,c)}ρ) ≤ (1 + 112 k²/q^w)(D(ρ‖F_{[0,s+w)}ρ) + D(ρ‖F_{[s,c)}ρ))`. -/
theorem Drel_latIndepCE_pathSitesV_prefix_glue (hq : 1 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {s w c : ℕ}
    (hswc : s + w ≤ c) (hc : c ≤ n) (hw : 896 * k ^ 2 ≤ q ^ w)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v 0 c) ρ) ≤ (1 + 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ w) *
      (Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v 0 (s + w)) ρ) +
        Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v s c) ρ)) := by
  rw [← indepF_full]
  refine (indepF_glue p p' α hq hpk v c (Nat.zero_le s) hswc hc hw hρ htr).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact indepF_le p p' α hq v hswc hρ
  · exact indepF_le p p' α hq v le_rfl hρ

/-- The constant of the chain at `η = 112 k²/q^M ≤ 1/8` is at most `2`. -/
theorem glueChain_const_le_two {η : ℝ} (h : η ≤ 1 / 8) : (1 + η) / (1 - η) ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **The block chain for the independent twirl** (PDF (6.4)): for `896 k² ≤ q^M`, `2 M ≤ n`, `p + p' ≤ k`,
`D(ρ‖F_V ρ) ≤ 2 Σ_{s < ivN n M} D(ρ‖F_{[s M, ivHi s)} ρ)`. -/
theorem Drel_latIndepCE_univ_le_two_mul_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤ 2 *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hw5 : 5 ≤ pfW q k := le_max_left _ _
  have hwq : 896 * k ^ 2 ≤ q ^ M := (le_pow_pfW hq k).trans (Nat.pow_le_pow_right (by omega) hM)
  have hη0 : (0 : ℝ) ≤ 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ M := by positivity
  have hη8 : 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ M ≤ 1 / 8 := glueFactor_le_eighth (by omega) hwq
  have h := Drel_univ_le_chain_mul_sum_blocks (F := latIndepCE (n := n) (q := q) p p' α)
    (fun S => isCondExp_latIndepCE p p' α S)
    (fun B L h X => latIndepCE_latIndepCE_of_subset p p' α hq1 h X)
    (fun B L h X => latIndepCE_comp_of_subset p p' α hq1 h X)
    (fun A B h X => latIndepCE_comm_of_disjoint p p' α h X)
    v (by omega : 1 ≤ M) hn hη0 (by linarith)
    (fun s c h1 h2 τ hτ hτtr => Drel_latIndepCE_pathSitesV_prefix_glue p p' α hq1 hpk v h1 h2 hwq hτ hτtr)
    hρ htr
  refine h.trans (mul_le_mul_of_nonneg_right (glueChain_const_le_two hη8) (Finset.sum_nonneg fun s _ => ?_))
  have hE := isCondExp_latIndepCE (n := n) (q := q) p p' α (pathSitesV v (ivLo M s) (ivHi n M s))
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- **The block chain for the Haar twirl**, ordinary sectors: for `896 k² ≤ q^M`, `2 M ≤ n`, `p = 0 ∨ p' = 0`,
`p + p' ≤ k`, `D(ρ‖E_V ρ) ≤ 2 Σ_{s < ivN n M} D(ρ‖E_{[s M, ivHi s)} ρ)`. -/
theorem Drel_regionCE_univ_le_two_mul_blocks (hq : 2 ≤ q) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {M : ℕ} (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α Finset.univ ρ) ≤ 2 *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel ρ (regionCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hw5 : 5 ≤ pfW q k := le_max_left _ _
  have hwq : 896 * k ^ 2 ≤ q ^ M := (le_pow_pfW hq k).trans (Nat.pow_le_pow_right (by omega) hM)
  have hη0 : (0 : ℝ) ≤ 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ M := by positivity
  have hη8 : 112 * (k : ℝ) ^ 2 / (q : ℝ) ^ M ≤ 1 / 8 := glueFactor_le_eighth (by omega) hwq
  have h := Drel_univ_le_chain_mul_sum_blocks (F := regionCE (n := n) (q := q) p p' α)
    (fun S => isCondExp_regionCE p p' α S)
    (fun B L h X => regionCE_regionCE_of_subset p p' α hq1 h X)
    (fun B L h X => (isCondExp_regionCE (q := q) p p' α B).comp_eq_of_comp_eq (isCondExp_regionCE p p' α L)
      (fun Y => regionCE_regionCE_of_subset p p' α hq1 h Y) X)
    (fun A B h X => LinearMap.congr_fun (regionCE_comm_of_disjoint p p' α h) X)
    v (by omega : 1 ≤ M) hn hη0 (by linarith)
    (fun s c h1 h2 τ hτ hτtr =>
      Drel_regionCE_pathSitesV_glue p p' α hq1 hs hpk v (Nat.zero_le s) h1 h2 hwq hτ hτtr)
    hρ htr
  refine h.trans (mul_le_mul_of_nonneg_right (glueChain_const_le_two hη8) (Finset.sum_nonneg fun s _ => ?_))
  have hE := isCondExp_regionCE (q := q) p p' α (pathSitesV v (ivLo M s) (ivHi n M s))
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- **Global twirl against the interval blocks**, any sector with `p + p' ≤ k`:
`D(ρ‖Eρ) ≤ 2 Σ_s D(ρ‖F_{block s} ρ)`. -/
theorem Drel_haarCE_le_two_mul_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel ρ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) ρ) :=
  (Drel_haarCE_le_latIndepCE_univ p p' α hρ htr).trans
    (Drel_latIndepCE_univ_le_two_mul_blocks p p' α hq hpk v hM hn hρ htr)

end Twirls

end StrongKDesign

end
