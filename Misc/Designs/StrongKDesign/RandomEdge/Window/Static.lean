import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Pairs.PairWeightOperator
import Designs.KCopies.Step5OneUnitaryOrTwo.Defect
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Step3RegionsToAll.IndependentBisection
import Misc.Designs.StrongKDesign.RandomEdge.Window.Bell
import Misc.Designs.StrongKDesign.RandomEdge.Window.Defs
import Designs.KCopies.Step3RegionsToAll.IndependentConnected

/-!
# The static inequality for two parts joined by an edge

Rows S1 to S5 of `Notes/wip/matched/LEAN_PLAN_WINDOW.md`. The sites are split into `A` and `Aᶜ`, `e = (x, y)` is an edge
between the parts and `σ` a coarse positive definite state (`E_A σ = σ = E_{Aᶜ} σ`), with `BellCap` in the mixed
sectors. Then `D(σ‖Eσ) ≤ C · D(σ‖E_e σ) + ε`, with `C` independent of the number of sites.

Mixed sector (`win_static_mixed`). With `Γ` = star of `x` in `A`, the edge `e`, star of `y` in `Aᶜ`:
`D(σ‖Eσ) ≤ D(σ‖Fσ) ≤ lcF · Σ_{z ∈ Γ} D(σ‖F_z σ)`, `F` the independent twirl; `lcF` depends on `q, k, Δ` only.
* An edge `z` inside `A`: `D(σ‖F_z σ) ≤ D(σ‖F_A σ) ≤ defect(A)`, since `E_A σ = σ`. By `BellCap` the defect of a region
  of `s` sites is at most `winG0 q k s = (k³ log q · s + k²) q^(−2s)`, so the `s` edges of a star cost
  `s · winG0 q k s`.
* The edge `e`: on `U = S ∪ S'`, `x ∈ S ⊆ A`, `y ∈ S' ⊆ Aᶜ`, `|S| = |S'| = ℓ`,
  `D(σ‖F_e σ) ≤ D(σ‖F_U σ) ≤ D(σ‖E_U σ) + defect(U) ≤ lcE(2ℓ) · D(σ‖E_e σ) + winG0 q k (2ℓ)`.
* `s · winG0 q k s → 0` (`win_exists_scale`), so one size `ℓ`, depending on `q, k, Δ, ε` only, makes the three error
  terms small. Then `C = lcF · lcE(2ℓ)` and `m₀ = ℓ`.

## Main results

* `win_connOn_stars` (S1), `win_Drel_latIndepCE_le` (S2), `win_defect_le`;
* **`win_static_mixed`** (S3), **`win_static_ordinary`** (S4), **`win_static`** (both);
* **`win_free_start`** (S5): `D(σ‖E_e σ) ≤ 4 k log q`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q k r r' : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## Two stars joined by an edge -/

/-- **S1**: two stars joined by an edge are a connected edge set. -/
theorem win_connOn_stars {S S' : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S') (hd : Disjoint S S') :
    ConnOn (insert s(x, y) ((S.erase x).image (fun z => s(x, z)) ∪ (S'.erase y).image (fun z => s(y, z))))
      (S ∪ S') := by
  have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hd hx (h ▸ hy)
  set Γ := insert s(x, y) ((S.erase x).image (fun z => s(x, z)) ∪ (S'.erase y).image (fun z => s(y, z))) with hΓ
  have m0 : s(x, y) ∈ Γ := Finset.mem_insert_self _ _
  have m1 : ∀ z ∈ S, z ≠ x → s(x, z) ∈ Γ := fun z hz h => Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, hz⟩)))
  have m2 : ∀ z ∈ S', z ≠ y → s(y, z) ∈ Γ := fun z hz h => Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, hz⟩)))
  have hcase : ∀ z ∈ Γ, z = s(x, y) ∨ (∃ t ∈ S, t ≠ x ∧ z = s(x, t)) ∨ ∃ t ∈ S', t ≠ y ∧ z = s(y, t) := by
    intro z hz
    simp only [hΓ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hz
    rcases hz with h | ⟨t, ⟨h1, h2⟩, h3⟩ | ⟨t, ⟨h1, h2⟩, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨t, h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨t, h2, h1, h3.symm⟩)
  have adj : ∀ a b : Fin n, a ≠ b → s(a, b) ∈ Γ → (SimpleGraph.fromEdgeSet (Γ : Set (Sym2 (Fin n)))).Reachable a b :=
    fun a b h1 h2 => ((SimpleGraph.fromEdgeSet_adj _).2 ⟨h2, h1⟩).reachable
  have hr : ∀ t ∈ S ∪ S', (SimpleGraph.fromEdgeSet (Γ : Set (Sym2 (Fin n)))).Reachable x t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · by_cases e : t = x
      · rw [e]
      · exact adj x t (Ne.symm e) (m1 t h e)
    · by_cases e : t = y
      · rw [e]; exact adj x y hxy m0
      · exact (adj x y hxy m0).trans (adj y t (Ne.symm e) (m2 t h e))
  refine ⟨?_, ?_, fun a ha b hb => (hr a ha).symm.trans (hr b hb)⟩
  · intro z hz
    rcases hcase z hz with rfl | ⟨t, -, h, rfl⟩ | ⟨t, -, h, rfl⟩
    · rwa [Sym2.mk_isDiag_iff]
    · rw [Sym2.mk_isDiag_iff]; exact Ne.symm h
    · rw [Sym2.mk_isDiag_iff]; exact Ne.symm h
  · intro t
    constructor
    · intro ht
      rcases Finset.mem_union.1 ht with h | h
      · by_cases e : t = x
        · exact ⟨_, m0, by rw [e]; exact Sym2.mem_mk_left _ _⟩
        · exact ⟨_, m1 t h e, Sym2.mem_mk_right _ _⟩
      · by_cases e : t = y
        · exact ⟨_, m0, by rw [e]; exact Sym2.mem_mk_right _ _⟩
        · exact ⟨_, m2 t h e, Sym2.mem_mk_right _ _⟩
    · rintro ⟨z, hz, htz⟩
      rcases hcase z hz with rfl | ⟨u, hu, -, rfl⟩ | ⟨u, hu, -, rfl⟩ <;> rcases Sym2.mem_iff.1 htz with rfl | rfl
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ hy
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ hy
      · exact Finset.mem_union_right _ hu

/-! ## The independent twirl against the shared twirl -/

/-- The defect of the region `B`: the bound of Eisert's Lemma 5.3 on `D(E_B σ‖F_B σ)`. -/
def winDft (B : Finset (Fin n)) (σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) : ℝ :=
  2 * (((r + 1 : ℕ) : ℝ) + ((r' + 1 : ℕ) : ℝ)) * Real.log ((q ^ B.card : ℕ) : ℝ) *
    (localPairProj B (r + 1) (r' + 1) α * σ).trace.re - Real.log (1 - pairZeta (q ^ B.card) (r + 1) (r' + 1))

/-- **S2**: `D(σ‖F_B σ) ≤ D(σ‖E_B σ) + defect`. -/
theorem win_Drel_latIndepCE_le (hq : 2 ≤ q) (B : Finset (Fin n)) (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1))
    (hζ : pairZeta (q ^ B.card) (r + 1) (r' + 1) < 1)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α B σ) ≤ Rqc.Drel σ (regionCE (r + 1) (r' + 1) α B σ) + winDft B σ := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have hq0 : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
  have : Nonempty (RegionSpec q B (r + 1) (r' + 1) α) := by unfold RegionSpec; infer_instance
  have hc := (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B).Drel_chain' σ (latIndepCE (r + 1) (r' + 1) α B σ)
  rw [regionCE_latIndepCE] at hc
  have h := Drel_regionCE_le' (B := B) (regionMixedBridge (q := q) B (r + 1) (r' + 1) α) (pow_pos (by omega) _)
    (by omega) (by omega) hα hζ hσ htr
  rw [indepBridge_regionMixedEquiv B (r + 1) (r' + 1) α] at h
  rw [hc]
  unfold winDft localPairProj
  linarith

/-! ## The size of the defect -/

/-- Bound on the defect of a region of `s` sites. -/
def winG0 (q k s : ℕ) : ℝ := ((k : ℝ) ^ 3 * Real.log q * s + (k : ℝ) ^ 2) / ((q : ℝ) ^ s) ^ 2

theorem win_winG0_nonneg (hq : 1 ≤ q) (k s : ℕ) : 0 ≤ winG0 q k s := by
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  unfold winG0
  positivity

/-- Under `BellCap` the defect of `B` is at most `winG0 q k |B|`. -/
theorem win_defect_le (hq : 2 ≤ q) (hpk : (r + 1) + (r' + 1) ≤ k) {B : Finset (Fin n)} (hB : 2 * k ≤ q ^ B.card)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (h : BellCap σ) : winDft B σ ≤ winG0 q k B.card := by
  have hB' : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by omega
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have h1 := win_localPair_le hq hB' hσ.posSemidef (fun i j => h B i j)
  have hpos : 0 < q ^ B.card := pow_pos (by omega) _
  have h2 := pairZeta_le hB' hpos
  have hH : (2 * (k : ℝ)) ≤ (q : ℝ) ^ B.card := by exact_mod_cast hB
  have hk1 : ((r + 1 : ℕ) : ℝ) + ((r' + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hr : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr' : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpp : 2 * (((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
    nlinarith only [sq_nonneg (((r + 1 : ℕ) : ℝ) - ((r' + 1 : ℕ) : ℝ)), mul_self_le_mul_self (add_nonneg hr hr') hk1]
  unfold winDft winG0
  rw [show Real.log ((q ^ B.card : ℕ) : ℝ) = B.card * Real.log q by rw [Nat.cast_pow, Real.log_pow]]
  rw [show (((q ^ B.card : ℕ)) : ℝ) = (q : ℝ) ^ B.card by push_cast; rfl] at h2
  unfold bellU at h1
  generalize pairZeta (q ^ B.card) (r + 1) (r' + 1) = ζ at h2 ⊢
  generalize (localPairProj B (r + 1) (r' + 1) α * σ).trace.re = w at h1 ⊢
  generalize ((r + 1 : ℕ) : ℝ) = P at *
  generalize ((r' + 1 : ℕ) : ℝ) = P' at *
  generalize (q : ℝ) ^ B.card = H at *
  have hH0 : 0 < H := by linarith
  have hHi : 0 < (H ^ 2)⁻¹ := by positivity
  have hw : w ≤ (k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹ := h1.trans (mul_le_mul_of_nonneg_right hpp hHi.le)
  have hz : ζ ≤ (k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹ := by
    rw [div_eq_mul_inv] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hpp hHi.le)
  have hz2 : (k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith only [hH, hk2]
  -- `−log(1 − ζ) ≤ 2 ζ'` for `ζ ≤ ζ' ≤ 1/2`
  have hlog : -Real.log (1 - ζ) ≤ (k : ℝ) ^ 2 * (H ^ 2)⁻¹ := by
    set t := (k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹ with ht
    have ht0 : 0 ≤ t := by positivity
    have h3 : Real.log (1 - t) ≤ Real.log (1 - ζ) := Real.log_le_log (by linarith) (by linarith)
    have h4 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - t by linarith)
    have h5 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith only [ht0, hz2]
    have h6 : (k : ℝ) ^ 2 * (H ^ 2)⁻¹ = 2 * t := by rw [ht]; ring
    linarith
  have hL : 0 ≤ (B.card : ℝ) * Real.log q := by positivity
  have h7 : 2 * (P + P') * (B.card * Real.log q) * w ≤
      2 * (k : ℝ) * (B.card * Real.log q) * ((k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  have h8 : ((k : ℝ) ^ 3 * Real.log q * B.card + (k : ℝ) ^ 2) / H ^ 2 =
      2 * (k : ℝ) * (B.card * Real.log q) * ((k : ℝ) ^ 2 / 2 * (H ^ 2)⁻¹) + (k : ℝ) ^ 2 * (H ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [h8]
  linarith

/-- **Choice of the size**: a size `s₀ ≥ 1`, depending on `q, k, ε` only, above which `2k ≤ q^s` and
`s · winG0 q k s ≤ ε`. -/
theorem win_exists_scale (hq : 2 ≤ q) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ s, s₀ ≤ s → 2 * k ≤ q ^ s ∧ (s : ℝ) * winG0 q k s ≤ ε := by
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_pow₀ (by exact_mod_cast (show 1 < q by omega)) two_ne_zero
  have t1 := (tendsto_pow_const_div_const_pow_of_one_lt 2 hq1).const_mul ((k : ℝ) ^ 3 * Real.log q)
  have t2 := (tendsto_pow_const_div_const_pow_of_one_lt 1 hq1).const_mul ((k : ℝ) ^ 2)
  have t := t1.add t2
  rw [mul_zero, mul_zero, add_zero] at t
  have e1 := t.eventually (gt_mem_nhds hε)
  have e2 := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < q by omega)).eventually_ge_atTop (2 * k)
  obtain ⟨s₀, h⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max 1 s₀, le_max_left _ _, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := h s ((le_max_right _ _).trans hs)
  refine ⟨h2, le_trans (le_of_eq ?_) h1.le⟩
  unfold winG0
  rw [← pow_mul, ← pow_mul, mul_comm s 2]
  ring

/-! ## S3: the mixed sector -/

/-- An edge inside a part costs nothing on a coarse state. -/
theorem win_edgeDE_eq_zero {p p' : ℕ} {B : Finset (Fin n)}
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hB : regionCE p p' α B σ = σ) {z : Sym2 (Fin n)}
    (hz : z.toFinset ⊆ B) : edgeDE p p' α σ z = 0 := by
  unfold edgeDE
  split_ifs with hz2
  · have hzz : s((Quot.out z).1, (Quot.out z).2) = z := Quot.out_eq z
    have m1 := Sym2.mem_mk_left (Quot.out z).1 (Quot.out z).2
    have m2 := Sym2.mem_mk_right (Quot.out z).1 (Quot.out z).2
    rw [hzz] at m1 m2
    have := gateCE_regionCE (q := q) p p' α ⟨Quot.out z, hz2⟩ (hz (Sym2.mem_toFinset.2 m1))
      (hz (Sym2.mem_toFinset.2 m2)) σ
    rw [hB] at this
    rw [this]
    simp [Rqc.Drel]
  · rfl

/-- An edge inside a part costs at most the defect of the part. -/
theorem win_edgeDF_le (hq : 2 ≤ q) (hpk : (r + 1) + (r' + 1) ≤ k) {B : Finset (Fin n)} (hBk : 2 * k ≤ q ^ B.card)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (h : BellCap σ) {z : Sym2 (Fin n)} (hz : z.toFinset ⊆ B) :
    edgeDF (r + 1) (r' + 1) α σ z ≤ Rqc.Drel σ (regionCE (r + 1) (r' + 1) α B σ) + winG0 q k B.card := by
  have hB' : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by omega
  have ha := pairAlpha_ge_half hB'
  have hpos : 0 < q ^ B.card := pow_pos (by omega) _
  have hζ : pairZeta (q ^ B.card) (r + 1) (r' + 1) < 1 := by
    refine (pairZeta_le hB' hpos).trans_lt ?_
    have hH : 2 * (((r + 1 : ℕ) : ℝ) + ((r' + 1 : ℕ) : ℝ)) ≤ ((q ^ B.card : ℕ) : ℝ) := by exact_mod_cast hB'
    have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have h2 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r')
    generalize ((r + 1 : ℕ) : ℝ) = P at *
    generalize ((r' + 1 : ℕ) : ℝ) = P' at *
    generalize ((q ^ B.card : ℕ) : ℝ) = H at *
    rw [div_lt_one (by nlinarith)]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * (P + P')) hH]
  have a1 := Drel_latIndepCE_mono (r + 1) (r' + 1) α (by omega : 1 ≤ q) hz hσ htr
  have a2 := win_Drel_latIndepCE_le hq B (by linarith) hζ hσ htr
  have a3 := win_defect_le hq hpk hBk hσ h
  unfold edgeDF
  linarith

/-- A crossing edge in the orientation from `A` to `Aᶜ`. -/
theorem win_crossing_ends {A : Finset (Fin n)} {e : Edge n} (he : IsConflict A e) :
    ∃ x y, x ∈ A ∧ y ∈ Aᶜ ∧ edgeSym e = s(x, y) := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, h1, Finset.mem_compl.2 h2, rfl⟩
  · exact ⟨_, _, h2, Finset.mem_compl.2 h1, Sym2.eq_swap⟩

theorem win_pair_subset {B : Finset (Fin n)} {x y : Fin n} (hx : x ∈ B) (hy : y ∈ B) : (s(x, y)).toFinset ⊆ B := by
  intro t ht
  rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 ht) with rfl | rfl
  exacts [hx, hy]

/-- The crossing edge: comparison on a set `U = S ∪ S'` of `2ℓ` sites around it. -/
theorem win_edgeDF_cross_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k)
    {A S S' : Finset (Fin n)} {e : Edge n} {x y : Fin n} (hS : S ⊆ A) (hS' : S' ⊆ Aᶜ) (hx : x ∈ S) (hy : y ∈ S')
    (he : edgeSym e = s(x, y)) (hU : 2 * k ≤ q ^ (S ∪ S').card)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (hc : Coarse A σ) (h : BellCap σ) :
    edgeDF (r + 1) (r' + 1) α σ s(x, y) ≤
      lcE q k Δ (S ∪ S').card * Rqc.Drel σ (gateCE (r + 1) (r' + 1) α e σ) + winG0 q k (S ∪ S').card := by
  have hd : Disjoint S S' := Finset.disjoint_of_subset_left hS (Finset.disjoint_of_subset_right hS'
    disjoint_compl_right)
  have hΓ := win_connOn_stars hx hy hd
  have h1 := win_edgeDF_le hq hpk hU hσ htr h
    (win_pair_subset (Finset.mem_union_left S' hx) (Finset.mem_union_right S hy))
  have h2 := Drel_regionCE_le_connOn (r + 1) (r' + 1) α (by omega) hΔ hgap (by omega) hpk hΓ
    ⟨_, Finset.mem_insert_self _ _⟩ hσ htr
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _), ← he, edgeDE_edgeSym] at h2
  · linarith
  · intro z hz hne
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hz
    rcases hz with hz | ⟨t, ⟨-, ht⟩, rfl⟩ | ⟨t, ⟨-, ht⟩, rfl⟩
    · exact absurd hz hne
    · exact win_edgeDE_eq_zero hc.1 (win_pair_subset (hS hx) (hS ht))
    · exact win_edgeDE_eq_zero hc.2 (win_pair_subset (hS' hy) (hS' ht))

/-- The edges of a star inside a part. -/
theorem win_star_sum_le (hq : 2 ≤ q) (hpk : (r + 1) + (r' + 1) ≤ k) {B : Finset (Fin n)} (hBk : 2 * k ≤ q ^ B.card)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (hB : regionCE (r + 1) (r' + 1) α B σ = σ) (h : BellCap σ) {x : Fin n} (hx : x ∈ B) :
    ∑ z ∈ (B.erase x).image (fun t => s(x, t)), edgeDF (r + 1) (r' + 1) α σ z ≤ B.card * winG0 q k B.card := by
  have hins : ∀ z ∈ (B.erase x).image (fun t => s(x, t)), edgeDF (r + 1) (r' + 1) α σ z ≤ winG0 q k B.card := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    have h1 := win_edgeDF_le hq hpk hBk hσ htr h (win_pair_subset hx (Finset.mem_of_mem_erase ht))
    rw [hB, show Rqc.Drel σ σ = 0 by simp [Rqc.Drel], zero_add] at h1
    exact h1
  have hs := Finset.sum_le_card_nsmul _ _ _ hins
  rw [nsmul_eq_mul] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (win_winG0_nonneg (by omega) k _))
  exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))

/-- **S3: the static inequality in the mixed sectors.** `C` and `m₀` depend on `q, k, Δ, ε` only. -/
theorem win_static_mixed (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (A : Finset (Fin n)), m₀ ≤ A.card → m₀ ≤ Aᶜ.card →
      ∀ r r' : ℕ, (r + 1) + (r' + 1) ≤ k → WinStaticAt q (r + 1) (r' + 1) A C ε := by
  have hF : 0 ≤ lcF q k Δ := by
    unfold lcF
    exact mul_nonneg (by unfold pfGamma; positivity) (lcE_nonneg (by omega) k hΔ _)
  obtain ⟨ℓ, hℓ, hs⟩ := win_exists_scale hq k (show 0 < ε / (3 * (lcF q k Δ + 1)) by positivity)
  set ε' := ε / (3 * (lcF q k Δ + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hFε : lcF q k Δ * (3 * ε') ≤ ε := by
    have h1 : (lcF q k Δ + 1) * (3 * ε') = ε := by
      rw [hε']
      field_simp
    nlinarith
  refine ⟨max 1 (lcF q k Δ * lcE q k Δ (2 * ℓ)), le_max_left _ _, ℓ, ?_⟩
  intro n A hA hA' r r' hpk α _ _ e he σ hσ htr hc hb
  obtain ⟨x, y, hx, hy, hxy⟩ := win_crossing_ends he
  have hdis : Disjoint A Aᶜ := disjoint_compl_right
  obtain ⟨S, hxS, hSA, hS⟩ := Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.2 hx)
    (by rw [Finset.card_singleton]; exact hℓ) hA
  obtain ⟨S', hyS', hSA', hS'⟩ := Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.2 hy)
    (by rw [Finset.card_singleton]; exact hℓ) hA'
  rw [Finset.singleton_subset_iff] at hxS hyS'
  have hU : (S ∪ S').card = 2 * ℓ := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hSA
      (Finset.disjoint_of_subset_right hSA' hdis)), hS, hS']
    ring
  obtain ⟨u1, u2⟩ := hs (2 * ℓ) (by omega)
  -- the comparison along the two stars
  have hΓ := win_connOn_stars hx hy hdis
  rw [Finset.union_compl] at hΓ
  have h1 := (Drel_haarCE_le_latIndepCE_univ (q := q) (r + 1) (r' + 1) α hσ htr).trans
    (Drel_latIndepCE_le_connOn (r + 1) (r' + 1) α hq hΔ hgap (by omega) (by omega) hpk hΓ
      ⟨_, Finset.mem_insert_self _ _⟩ (Finset.Subset.refl _) hσ htr)
  have hnn := edgeDF_nonneg (r + 1) (r' + 1) α hσ htr
  have h2 : ∑ z ∈ insert s(x, y) ((A.erase x).image (fun z => s(x, z)) ∪ (Aᶜ.erase y).image (fun z => s(y, z))),
      edgeDF (r + 1) (r' + 1) α σ z ≤ edgeDF (r + 1) (r' + 1) α σ s(x, y) +
        (∑ z ∈ (A.erase x).image (fun z => s(x, z)), edgeDF (r + 1) (r' + 1) α σ z +
          ∑ z ∈ (Aᶜ.erase y).image (fun z => s(y, z)), edgeDF (r + 1) (r' + 1) α σ z) := by
    have a1 : ∀ (z₀ : Sym2 (Fin n)) (Γ : Finset (Sym2 (Fin n))), ∑ z ∈ insert z₀ Γ, edgeDF (r + 1) (r' + 1) α σ z ≤
        edgeDF (r + 1) (r' + 1) α σ z₀ + ∑ z ∈ Γ, edgeDF (r + 1) (r' + 1) α σ z := by
      intro z₀ Γ
      by_cases hz : z₀ ∈ Γ
      · rw [Finset.insert_eq_of_mem hz]
        linarith [hnn z₀]
      · rw [Finset.sum_insert hz]
    refine (a1 _ _).trans (add_le_add le_rfl ?_)
    have a2 := Finset.sum_union_inter (s₁ := (A.erase x).image (fun z => s(x, z)))
      (s₂ := (Aᶜ.erase y).image (fun z => s(y, z))) (f := edgeDF (r + 1) (r' + 1) α σ)
    have a3 := Finset.sum_nonneg fun z (_ : z ∈ (A.erase x).image (fun z => s(x, z)) ∩
      (Aᶜ.erase y).image (fun z => s(y, z))) => hnn z
    linarith
  have h3 := win_star_sum_le hq hpk (hs _ hA).1 hσ htr hc.1 hb hx
  have h4 := win_star_sum_le hq hpk (hs _ hA').1 hσ htr hc.2 hb hy
  have h5 := win_edgeDF_cross_le hq hΔ hgap hpk hSA hSA' hxS hyS' hxy (by rw [hU]; exact u1) hσ htr hc hb
  rw [hU] at h5
  have h6 : winG0 q k (2 * ℓ) ≤ ε' := by
    refine le_trans (le_mul_of_one_le_left (win_winG0_nonneg (by omega) k _) ?_) u2
    exact_mod_cast (show 1 ≤ 2 * ℓ by omega)
  have h7 := (hs _ hA).2
  have h8 := (hs _ hA').2
  have hD := Rqc.Drel_nonneg hσ.posSemidef ((isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).posDef hσ) htr
    (by rw [(isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).trace, htr])
  have h9 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans (show _ ≤ lcE q k Δ (2 * ℓ) *
    Rqc.Drel σ (gateCE (r + 1) (r' + 1) α e σ) + 3 * ε' by linarith)) hF)
  have h10 := mul_le_mul_of_nonneg_right (le_max_right 1 (lcF q k Δ * lcE q k Δ (2 * ℓ))) hD
  rw [mul_add, ← mul_assoc] at h9
  linarith

/-! ## S4: the ordinary sectors -/

/-- **S4: the static inequality in the ordinary sectors**, without error term. -/
theorem win_static_ordinary (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (A : Finset (Fin n)) :
    WinStaticAt q p p' A (3 * arbK4 q k Δ * pfCpath q k Δ) 0 := by
  classical
  intro α _ _ e he σ hσ htr hc _
  obtain ⟨x, y, hx, hy, hxy⟩ := win_crossing_ends he
  set B : List (Edge n) := e :: (Finset.univ.filter fun e' : Edge n => ¬ IsConflict A e').toList with hB
  have hmem : ∀ e', ¬ IsConflict A e' → e' ∈ B := fun e' h =>
    List.mem_cons_of_mem _ (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hn : 2 ≤ n := by
    have h1 := e.1.1.2
    have h2 := e.1.2.2
    have h3 : e.1.1.val ≠ e.1.2.val := fun h => e.2 (Fin.ext h)
    omega
  -- two sites of the same part are joined by an edge of the list
  have hsame : ∀ u v : Fin n, (u ∈ A ↔ v ∈ A) → (gateGraph B).Reachable u v := by
    intro u v huv
    by_cases h : u = v
    · rw [h]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨⟨(u, v), h⟩, hmem _ ?_, rfl⟩, h⟩)
      unfold IsConflict
      simp only
      tauto
  have hcr : (gateGraph B).Reachable x y := by
    refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, List.mem_cons_self, hxy.symm⟩, ?_⟩)
    rintro rfl
    exact Finset.mem_compl.1 hy hx
  have hyA := Finset.mem_compl.1 hy
  have hreach : ∀ u, (gateGraph B).Reachable x u := by
    intro u
    by_cases hu : u ∈ A
    · exact hsame x u (by tauto)
    · exact hcr.trans (hsame y u (by tauto))
  have hW : IsWindow B := by
    have : Nonempty (Fin n) := ⟨x⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  have h := Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn hW hσ htr
  have hsum : ∑ i : Fin B.length, Rqc.Drel σ (gateCE p p' α B[i] σ) = Rqc.Drel σ (gateCE p p' α e σ) := by
    have e1 : ∑ i : Fin B.length, Rqc.Drel σ (gateCE p p' α B[i] σ) =
        (B.map fun e' => Rqc.Drel σ (gateCE p p' α e' σ)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ofFn_getElem_eq_map B fun e' => Rqc.Drel σ (gateCE p p' α e' σ)
    rw [e1, hB, List.map_cons, List.sum_cons, Finset.sum_map_toList]
    refine add_eq_left.2 (Finset.sum_eq_zero fun e' he' => ?_)
    have h1 := (Finset.mem_filter.1 he').2
    have h2 : gateCE p p' α e' σ = σ := by
      unfold IsConflict at h1
      by_cases hu : e'.1.1 ∈ A
      · have := gateCE_regionCE (q := q) p p' α e' hu (by tauto) σ
        rwa [hc.1] at this
      · have := gateCE_regionCE (q := q) p p' α e' (Finset.mem_compl.2 hu)
          (Finset.mem_compl.2 (by tauto : e'.1.2 ∉ A)) σ
        rwa [hc.2] at this
    rw [h2]
    simp [Rqc.Drel]
  rw [hsum] at h
  rw [add_zero]
  exact h

/-! ## All sectors, and the free start -/

/-- **The static inequality in every sector `p + p' ≤ k`.** -/
theorem win_static (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (A : Finset (Fin n)), m₀ ≤ A.card → m₀ ≤ Aᶜ.card →
      WinStatic q k A C ε := by
  obtain ⟨C, hC, m₀, h⟩ := win_static_mixed hq hΔ hgap hε
  refine ⟨max C (3 * arbK4 q k Δ * pfCpath q k Δ), le_max_of_le_left hC, m₀, fun n A h1 h2 p p' hp α _ _ e he σ hσ htr
    hc hb => ?_⟩
  have hD := Rqc.Drel_nonneg hσ.posSemidef ((isCondExp_gateCE (q := q) p p' α e).posDef hσ) htr
    (by rw [(isCondExp_gateCE (q := q) p p' α e).trace, htr])
  have key : ∀ C' ε', C' ≤ max C (3 * arbK4 q k Δ * pfCpath q k Δ) → ε' ≤ ε → WinStaticAt q p p' A C' ε' →
      Rqc.Drel σ (haarCE p p' α σ) ≤
        max C (3 * arbK4 q k Δ * pfCpath q k Δ) * Rqc.Drel σ (gateCE p p' α e σ) + ε := by
    intro C' ε' h3 h4 h5
    exact (h5 α e he σ hσ htr hc hb).trans (add_le_add (mul_le_mul_of_nonneg_right h3 hD) h4)
  rcases p with _ | r
  · exact key _ _ (le_max_right _ _) hε.le (win_static_ordinary hq hΔ hgap (Or.inl rfl) hp A)
  · rcases p' with _ | r'
    · exact key _ _ (le_max_right _ _) hε.le (win_static_ordinary hq hΔ hgap (Or.inr rfl) hp A)
    · exact key _ _ (le_max_left _ _) le_rfl (h n A h1 h2 r r' hp)

/-- **S5**: one gate changes the relative entropy by at most its index, `D(σ‖E_e σ) ≤ 4 k log q`. -/
theorem win_free_start (hq : 2 ≤ q) {p p' : ℕ} (hpk : p + p' ≤ k) {α : Type} [Fintype α] [DecidableEq α] (e : Edge n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (gateCE p p' α e σ) ≤ 4 * k * Real.log q := by
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  let s : Fin 2 ↪ Fin n := ⟨![e.1.1, e.1.2], by
    intro a b hab
    have h := e.2
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have hB : ∀ t, t ∈ ({e.1.1, e.1.2} : Finset (Fin n)) ↔ ∃ j, s j = t := by
    intro t
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
    exact or_congr eq_comm eq_comm
  have h1 := Drel_gateCE_le_regionCE p p' α e (B := {e.1.1, e.1.2}) (by simp) (by simp) hσ htr
  rw [regionCE_eq_blockTwirl s hB p p' α] at h1
  have h2 := Drel_blockTwirl_le_index s p p' α (by omega : 1 ≤ q) hσ htr
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ hlq))
  have h3 : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
  push_cast at h3 ⊢
  linarith

end StrongKDesign

end
