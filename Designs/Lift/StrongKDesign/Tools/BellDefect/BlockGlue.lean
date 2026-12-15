import StrongKDesign.Witness.IndepPath
import StrongKDesign.Graph.Cells.CellTwirl

/-!
# Interval blocks and the gluing of the independent twirl

For a block length `M` and `n` sites in an order `v`, the interval blocks are
`[s M, ivHi s)` for `s < ivN = n / M - 1`; consecutive blocks overlap in `M` positions, the last one is stretched
to `n`.

## Main definitions

* `ivN n M = n / M - 1`, `ivLo M s = s * M`, `ivHi n M s` (`= n` for the last block, `(s + 2) * M` otherwise).

## Main results

* arithmetic: `one_le_ivN`, `ivLo_lt_ivHi`, `ivHi_le`, `two_mul_le_ivHi_sub_ivLo`, `ivHi_sub_ivLo_lt`,
  `exists_block_of_short`, `card_blocks_pair_le_two`;
* `Drel_latIndepCE_mono'`: `D(σ‖F_S σ) ≤ D(σ‖F_T σ)` for `S ⊆ T`;
* **`Drel_latIndepCE_univ_le_blocks`**: `D(σ‖F_univ σ) ≤ pfGamma · 3M · Σ_s D(σ‖F_{block s} σ)` for
  `32 pfW q k ≤ M`, `2 M ≤ n`;
* `Drel_haarCE_le_latIndepCE_univ` (in `Witness/IndepPath.lean`) is the inequality
  `D(σ‖E σ) ≤ D(σ‖F_univ σ)`; `Drel_haarCE_le_blocks` combines it with the above.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## Arithmetic of the blocks -/

/-- The number of interval blocks. -/
def ivN (n M : ℕ) : ℕ := n / M - 1

/-- The first position of block `s`. -/
def ivLo (M s : ℕ) : ℕ := s * M

/-- One past the last position of block `s`; the last block ends at `n`. -/
def ivHi (n M s : ℕ) : ℕ := if s + 1 = ivN n M then n else (s + 2) * M

section Arith

variable {n M : ℕ}

theorem iv_key (hM : 1 ≤ M) (hn : 2 * M ≤ n) : 2 ≤ n / M ∧ n / M * M ≤ n ∧ n < (n / M + 1) * M := by
  refine ⟨?_, Nat.div_mul_le_self n M, ?_⟩
  · exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  · rw [add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := n) hM
    omega

theorem one_le_ivN (hM : 1 ≤ M) (hn : 2 * M ≤ n) : 1 ≤ ivN n M := by
  have := (iv_key hM hn).1
  unfold ivN; omega

theorem ivHi_of_last {s : ℕ} (h : s + 1 = ivN n M) : ivHi n M s = n := by simp [ivHi, h]

theorem ivHi_of_not_last {s : ℕ} (h : s + 1 ≠ ivN n M) : ivHi n M s = (s + 2) * M := by simp [ivHi, h]

/-- Facts about the last block: `n / M = s + 2`. -/
theorem iv_last {s : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) (h : s + 1 = ivN n M) :
    s * M + 2 * M ≤ n ∧ n < s * M + 3 * M := by
  obtain ⟨h2, h3, h4⟩ := iv_key hM hn
  have hm : n / M = s + 2 := by unfold ivN at h; omega
  rw [hm] at h3 h4
  constructor <;> nlinarith

theorem ivLo_lt_ivHi (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    ivLo M s < ivHi n M s := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; nlinarith

theorem ivHi_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (hs : s < ivN n M) : ivHi n M s ≤ n := by
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]
  · rw [ivHi_of_not_last h]
    obtain ⟨h2, h3, h4⟩ := iv_key hM hn
    have : s + 2 ≤ n / M := by unfold ivN at hs h; omega
    exact (Nat.mul_le_mul_right M this).trans h3

theorem two_mul_le_ivHi_sub_ivLo (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    2 * M ≤ ivHi n M s - ivLo M s := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; have : (s + 2) * M = s * M + 2 * M := by ring
    omega

theorem ivHi_sub_ivLo_lt (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (_hs : s < ivN n M) :
    ivHi n M s - ivLo M s < 3 * M := by
  unfold ivLo
  by_cases h : s + 1 = ivN n M
  · rw [ivHi_of_last h]; have := iv_last hM hn h; omega
  · rw [ivHi_of_not_last h]; have : (s + 2) * M = s * M + 2 * M := by ring
    omega

/-- Every short interval `[a, c)` lies in a block. -/
theorem exists_block_of_short (hM : 1 ≤ M) (hn : 2 * M ≤ n) {a c : ℕ} (hac : a < c) (hcn : c ≤ n)
    (hcM : c - a ≤ M) : ∃ s < ivN n M, ivLo M s ≤ a ∧ c ≤ ivHi n M s := by
  have h1 := one_le_ivN hM hn
  by_cases ha : a / M ≤ ivN n M - 1
  · refine ⟨a / M, by omega, Nat.div_mul_le_self a M, ?_⟩
    by_cases h : a / M + 1 = ivN n M
    · rw [ivHi_of_last h]; exact hcn
    · rw [ivHi_of_not_last h]
      have := Nat.lt_div_mul_add (a := a) hM
      have e : (a / M + 2) * M = a / M * M + 2 * M := by ring
      omega
  · refine ⟨ivN n M - 1, by omega, ?_, ?_⟩
    · have : ivN n M ≤ a / M := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).1 this
      unfold ivLo
      have e : (ivN n M - 1) * M + M = ivN n M * M := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · rw [ivHi_of_last (by omega)]; exact hcn

/-- Each position `i` is an inner position of at most two blocks. -/
theorem card_blocks_pair_le_two (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : ℕ) :
    ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card ≤ 2 := by
  have h1 := one_le_ivN hM hn
  have hmem : ∀ s ∈ (Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s,
      s ≤ i / M ∧ (s + 1 = ivN n M ∨ i / M ≤ s + 1) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 hs2, ?_⟩
    by_cases h : s + 1 = ivN n M
    · exact Or.inl h
    · right
      rw [ivHi_of_not_last h] at hs3
      have : i / M < s + 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      omega
  by_cases hc : ivN n M ≤ i / M + 1
  · -- the set lies in `{ivN - 2, ivN - 1}`
    have hsub : ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        {ivN n M - 2, ivN n M - 2 + 1} := by
      intro s hs
      have := hmem s hs
      have hlt : s < ivN n M := (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hsub : ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        {i / M - 1, i / M - 1 + 1} := by
      intro s hs
      have := hmem s hs
      have hlt : s < ivN n M := (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

end Arith

/-! ## Monotonicity and the gluing inequality -/

section Glue

variable {n q k : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `D(σ‖F_S σ) ≤ D(σ‖F_T σ)` for `S ⊆ T`. -/
theorem Drel_latIndepCE_mono' (hq : 1 ≤ q) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE p p' α S σ) ≤ Rqc.Drel σ (latIndepCE p p' α T σ) := by
  have hS := isCondExp_latIndepCE (n := n) (q := q) p p' α S
  have hT := isCondExp_latIndepCE (n := n) (q := q) p p' α T
  have h := hS.Drel_chain' σ (latIndepCE p p' α T σ)
  rw [latIndepCE_latIndepCE_of_subset p p' α hq hST] at h
  have h0 := Rqc.Drel_nonneg (hS.posDef hσ).posSemidef (hT.posDef hσ) (by rw [hS.trace]; exact htr)
    (by rw [hT.trace]; exact htr)
  linarith

theorem pathSitesV_subset (v : Fin n ≃ Fin n) {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') :
    pathSitesV v a b ⊆ pathSitesV v a' b' := by
  intro s hs
  rw [mem_pathSitesV_iff] at hs ⊢
  omega

/-- **Gluing of the independent twirl over the interval blocks**. -/
theorem Drel_latIndepCE_univ_le_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE p p' α Finset.univ σ) ≤ pfGamma * (3 * M) *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ) := by
  have hw5 : 5 ≤ pfW q k := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  set D : ℕ → ℝ := fun s => Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ)
    with hD
  have hDnn : ∀ s, 0 ≤ D s := fun s => by
    have hF := isCondExp_latIndepCE (n := n) (q := q) p p' α (pathSitesV v (ivLo M s) (ivHi n M s))
    exact Rqc.Drel_nonneg hσ.posSemidef (hF.posDef hσ) htr (by rw [hF.trace]; exact htr)
  set d : ℕ → ℝ := fun i => ∑ s ∈ Finset.range (ivN n M),
    if ivLo M s ≤ i ∧ i + 1 < ivHi n M s then D s else 0 with hd
  have hdnn : ∀ i, 0 ≤ d i := fun i =>
    Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hDnn s; exact le_rfl]
  have hleaf : ∀ a c, a + 2 ≤ c → c ≤ n → c - a ≤ 32 * pfW q k →
      Rqc.Drel σ (latIndepCE p p' α (pathSitesV v a c) σ) ≤ 1 * ∑ i ∈ Finset.Ico a (c - 1), d i := by
    intro a c hac hcn hca
    obtain ⟨s, hs, hlo, hhi⟩ := exists_block_of_short hM1 hn (by omega : a < c) hcn (by omega)
    have h1 := Drel_latIndepCE_mono' (p := p) (p' := p') (α := α) (by omega : 1 ≤ q)
      (pathSitesV_subset v hlo hhi) hσ htr
    have h2 : D s ≤ ∑ i ∈ Finset.Ico a (c - 1), d i := by
      have ha : a ∈ Finset.Ico a (c - 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
      have hda : D s ≤ d a := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun s => if ivLo M s ≤ a ∧ a + 1 < ivHi n M s
          then D s else 0) (fun s _ => by split_ifs <;> [exact hDnn s; exact le_rfl])
          (Finset.mem_range.2 hs))
        have hc : ivLo M s ≤ a ∧ a + 1 < ivHi n M s := ⟨hlo, by omega⟩
        simp [hc]
      exact hda.trans (Finset.single_le_sum (f := d) (fun i _ => hdnn i) ha)
    rw [one_mul]
    exact h1.trans h2
  have hmain := Drel_latIndepCE_prefix_le_pf (p := p) (p' := p') (α := α) hq hpk v
    (N := n) (by omega) le_rfl (K := 1) zero_le_one hdnn hσ htr hleaf
  rw [pathSitesV_zero_full] at hmain
  refine hmain.trans ?_
  rw [one_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- exchange the sums
  have hex : ∑ i ∈ Finset.Ico 0 (n - 1), d i =
      ∑ s ∈ Finset.range (ivN n M), D s *
        (((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card : ℝ) := by
    simp only [hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hex, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hcard : (((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s).card : ℝ) ≤
      3 * M := by
    have hsub : ((Finset.Ico 0 (n - 1)).filter fun i => ivLo M s ≤ i ∧ i + 1 < ivHi n M s) ⊆
        Finset.Ico (ivLo M s) (ivHi n M s - 1) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]
      omega
    have h4 := ivHi_sub_ivLo_lt hM1 hn hs
    have h5 : ((Finset.Ico (ivLo M s) (ivHi n M s - 1)).card : ℝ) ≤ 3 * M := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : ivHi n M s - 1 - ivLo M s ≤ 3 * M)
    have h6 := Finset.card_le_card hsub
    exact (Nat.cast_le (α := ℝ).2 h6).trans h5
  calc D s * _ ≤ D s * (3 * M) := mul_le_mul_of_nonneg_left hcard (hDnn s)
    _ = 3 * M * D s := mul_comm _ _

/-- **Shared twirl against the interval blocks**: `D(σ‖Eσ) ≤ Γ · 3M · Σ_s D(σ‖F_{block s} σ)`. -/
theorem Drel_haarCE_le_blocks (hq : 2 ≤ q) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {M : ℕ}
    (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤ pfGamma * (3 * M) *
      ∑ s ∈ Finset.range (ivN n M),
        Rqc.Drel σ (latIndepCE p p' α (pathSitesV v (ivLo M s) (ivHi n M s)) σ) :=
  (Drel_haarCE_le_latIndepCE_univ p p' α hσ htr).trans (Drel_latIndepCE_univ_le_blocks hq hpk v hM hn hσ htr)

end Glue

end StrongKDesign
