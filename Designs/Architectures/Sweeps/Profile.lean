import Architectures.Sweeps.ProfileStatement
import Architectures.TwoDesign
import StrongDesign.Core.BlockProof
import StrongDesign.ProofMeasurable
import StrongKDesign.Bridge2
import StrongKDesign.Middle.SweepMiddle

/-!
# Two copies on any connected graph: proofs from the edge boundaries

The proofs of `Architectures/Sweeps/ProfileStatement.lean`. The `k = 2` input is `StrongDesign.sweepBoundary`, with the
windows of the schedule as deterministic blocks.

## Main results

* **`profileK2`**, **`profileSweepK`**.
* **`boundarySumHalf`**, **`boundarySumLog`**.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ## The edge profile -/

theorem edgeProfile_le [DecidableRel G.Adj] {s : ℕ} {A : Finset (Fin n)} (h1 : s ≤ A.card) (h2 : s ≤ n - A.card) :
    edgeProfile G s ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card :=
  Nat.sInf_le ⟨A, h1, h2, by congr⟩

theorem exists_edgeProfile (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s : ℕ} (hs : s ≤ n / 2) :
    ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧
      ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card = edgeProfile G s := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := s)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hne : {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧
      ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card = m}.Nonempty := ⟨_, A, hA.ge, by omega, rfl⟩
  obtain ⟨B, h1, h2, h3⟩ := Nat.sInf_mem hne
  exact ⟨B, h1, h2, h3.trans (by unfold edgeProfile; congr!)⟩

theorem le_edgeProfile [DecidableRel G.Adj] {s : ℕ} {c : ℝ} (hs : s ≤ n / 2)
    (h : ∀ A : Finset (Fin n), s ≤ A.card → s ≤ n - A.card →
      c ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card) : c ≤ edgeProfile G s := by
  obtain ⟨A, h1, h2, h3⟩ := exists_edgeProfile G hs
  rw [← h3]
  exact h A h1 h2

theorem one_le_edgeProfile (hG : G.Connected) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n / 2) : 1 ≤ edgeProfile G s := by
  classical
  obtain ⟨A, h1, h2, h3⟩ := exists_edgeProfile G hs
  obtain ⟨u, hu⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v, hv⟩ : Aᶜ.Nonempty := Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (A : Set (Fin n)) hu (Finset.mem_compl.1 hv)
  rw [← h3]
  refine Finset.card_pos.2 ⟨(d.fst, d.snd), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, d.adj⟩⟩
  · simpa using hd1
  · exact Finset.mem_compl.2 (by simpa using hd2)

theorem edgeProfile_mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n / 2) : edgeProfile G s ≤ edgeProfile G t := by
  classical
  obtain ⟨A, h1, h2, h3⟩ := exists_edgeProfile G ht
  rw [← h3]
  exact edgeProfile_le (hst.trans h1) (hst.trans h2)

theorem boundarySum_nonneg (G : SimpleGraph (Fin n)) : 0 ≤ boundarySum G :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem admissibleF_edgeProfile (hG : G.Connected) : AdmissibleF n fun s => (edgeProfile G s : ℝ) :=
  ⟨fun _ h1 h2 => Nat.one_le_cast.2 (one_le_edgeProfile hG h1 h2),
    fun _ _ _ hst ht => Nat.cast_le.2 (edgeProfile_mono hst ht)⟩

/-! ## The strong 2-design -/

/-- **`ProfileK2` holds.** -/
theorem profileK2 : ProfileK2 := by
  intro n q Δ G _ hn hq hG hdeg ε hε hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨W, Bw, hP, hS⟩ := hS
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  have hW := boundarySum_nonneg G
  have hL : 0 ≤ Real.log (2 * n / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn2])
  have hcount : 16 * (Δ * sigmaF n fun s => (edgeProfile G s : ℝ)) + 18 * Real.log (2 * n / ε) ≤
      Real.log 2 * R := by
    change 16 * (Δ * boundarySum G) + 18 * Real.log (2 * n / ε) ≤ Real.log 2 * R
    have l2 := Real.log_two_gt_d9
    norm_num at l2
    have l0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hx : 0 ≤ (Δ : ℝ) * boundarySum G := mul_nonneg (Nat.cast_nonneg _) hW
    unfold boundaryR₂ at hR
    have h1 := mul_le_mul_of_nonneg_left hR l0
    have h2 := mul_le_mul_of_nonneg_right l2.le hx
    have h3 := mul_le_mul_of_nonneg_right l2.le hL
    linarith only [h1, h2, h3, hx, hL]
  have hmeas : MeasErrLe (q := q) S ε := by
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    rw [← TwoDesign.advantage_concat_fixed S _ hflat]
    refine sweepBoundary n q G hq hn Δ (fun s => (edgeProfile G s : ℝ)) ε _ R hdeg (admissibleF_edgeProfile hG)
      (fun A _ => by exact_mod_cast edgeProfile_le (min_le_left _ _) (min_le_right _ _)) hε hε1 ?_ hcount Q₁ Q₂ α x
    have hc := TwoDesign.le_countBlocks_windows
      (P := fun B => ∀ ω : B.Ω, B.prob ω ≠ 0 → CoversG G (B.sched ω)) R Bw (fun k => W k.succ)
      fun k _ _ => hP k
    refine hc.trans ?_
    classical
    unfold countBlocks
    rw [List.map_cons, List.countP_cons]
    exact Nat.le_add_right _ _
  exact ⟨sErrLe_two_of_measErrLe hmeas, mErrLe_of_measErrLe hmeas⟩

/-- **`ProfileSweepK` holds.** -/
theorem profileSweepK : ProfileSweepK := by
  intro n q k g Δ ε G _ R M S hn hq hg hk hε0 hε1 hG hdeg hS hR
  exact sweepDesignK n q k g ε G (GraphSweep G g) (boundaryR₂ Δ G) R M S hn hq hg hk hε0 hε1 hG (fun _ h => h)
    (K2Windows.tiled fun ε' h0 h1 R M S hS hR =>
      profileK2 n q Δ G hn hq hG hdeg ε' h0 h1 R M S (hasWindows_mono hS fun _ hB => hB.1.2) hR)
    hS hR

/-! ## The two evaluations -/

/-- **`BoundarySumHalf` holds.** -/
theorem boundarySumHalf : BoundarySumHalf := by
  intro n G hG
  have h : boundarySum G ≤ ∑ _s ∈ Icc 1 (n / 2), (1 : ℝ) := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have h1 : (1 : ℝ) ≤ edgeProfile G s := by exact_mod_cast one_le_edgeProfile hG hs.1 hs.2
    rw [div_le_one (by linarith only [h1])]
    exact h1
  refine h.trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  exact Nat.cast_div_le

/-- **`BoundarySumLog` holds.** -/
theorem boundarySumLog : BoundarySumLog := by
  intro n G _ h hh hexp
  have h1 : boundarySum G ≤ ∑ s ∈ Icc 1 (n / 2), (s : ℝ)⁻¹ / h := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs.1
    have h2 : h * s ≤ edgeProfile G s := by
      refine le_edgeProfile hs.2 fun A hA hA' => ?_
      have hAn : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
      have hcompl : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      rcases Nat.le_total (2 * A.card) n with h2 | h2
      · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) hh.le).trans (hexp A (by omega) h2)
      · refine (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ Aᶜ.card by exact_mod_cast (by omega : s ≤ Aᶜ.card))
          hh.le).trans ((hexp Aᶜ (by omega) (by omega)).trans (Nat.cast_le.2 ?_))
        refine Finset.card_le_card_of_injOn Prod.swap (fun x hx => ?_) (Prod.swap_injective.injOn)
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, compl_compl] at hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.symm⟩
    refine (one_div_le_one_div_of_le (by positivity) h2).trans_eq ?_
    field_simp
  have h3 : ∑ s ∈ Icc 1 (n / 2), (s : ℝ)⁻¹ = (harmonic (n / 2) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← Finset.sum_div, h3] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hh.le)
  refine (harmonic_le_one_add_log _).trans ?_
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith only [Real.log_natCast_nonneg n]
  · have : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n 2)
    linarith only [this]

end StrongKDesign

end
