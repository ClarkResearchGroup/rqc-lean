import Designs.Model.LayeredSweep
import Designs.Model.SweepStatement
import Designs.Strong.Additive.HigherMoments.Sweeps.Design
import Designs.Strong.Additive.HigherMoments.Sweeps.DesignPoly
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamPathStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamUnified
import Designs.Strong.Additive.SecondMoments.Sweeps.Profile
import Designs.Strong.Additive.SecondMoments.Sweeps.ProfileStatement
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph

/-!
# One fixed sweep repeated: strong `k`-designs

Proofs of the statements of `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`: the two-copy counts
`profileK2`, `diameterSweeps` and
`pathPowerK2` are inserted into `SweepSharpDesign` (`profileK2`) and `SweepSharpDesignPoly`.

## Main results

* `graphSweep_of_layeredSweep`: a layered sweep on a graph of maximum degree `Δ` is a `g`-sweep for `g ≥ 2Δ`;
* **`periodicProfileDesign`**, **`periodicDesign`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A layered sweep of a connected graph of maximum degree `Δ` is a graph sweep. -/
theorem graphSweep_of_layeredSweep {n Δ χ g : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : List (Edge n)} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) (hg : 2 * Δ ≤ g)
    (h : LayeredSweep G χ B) : GraphSweep G g B := by
  classical
  obtain ⟨hadj, hcov, hnd, -⟩ := h
  have hcov' : ∀ u v, G.Adj u v → ∃ e ∈ B, edgeSym e = s(u, v) := fun u v huv =>
    List.mem_map.1 (hcov u v huv)
  have hwin : IsWindow B := by
    have hG : gateGraph B = G := by
      ext u v
      rw [gateGraph, SimpleGraph.fromEdgeSet_adj]
      constructor
      · rintro ⟨⟨e, he, hs⟩, -⟩
        have h1 : s(e.1.1, e.1.2) ∈ G.edgeSet := hadj e he
        rw [show s(e.1.1, e.1.2) = s(u, v) from hs.symm] at h1
        exact h1
      · intro huv
        obtain ⟨e, he, hs⟩ := hcov' u v huv
        exact ⟨⟨e, he, hs.symm⟩, huv.ne⟩
    unfold IsWindow
    rw [hG]
    exact hconn
  have hcard : ∀ i : Fin B.length,
      (Finset.univ.filter fun j : Fin B.length => Touches (B.get i) (B.get j)).card ≤ g := by
    intro i
    set e := B.get i
    have hle : (Finset.univ.filter fun j : Fin B.length => Touches e (B.get j)).card ≤
        (G.incidenceFinset e.1.1 ∪ G.incidenceFinset e.1.2).card := by
      refine Finset.card_le_card_of_injOn (fun j => edgeSym (B.get j)) (fun j hj => ?_) (fun a _ b _ hab => ?_)
      · have ht : Touches e (B.get j) := (Finset.mem_filter.1 hj).2
        have hmem : edgeSym (B.get j) ∈ G.edgeSet := hadj _ (List.get_mem B j)
        simp only [Finset.coe_union, Set.mem_union, SimpleGraph.coe_incidenceFinset]
        rcases ht with h | h | h | h
        · exact Or.inl ⟨hmem, by rw [h]; exact Sym2.mem_mk_left _ _⟩
        · exact Or.inl ⟨hmem, by rw [h]; exact Sym2.mem_mk_right _ _⟩
        · exact Or.inr ⟨hmem, by rw [h]; exact Sym2.mem_mk_left _ _⟩
        · exact Or.inr ⟨hmem, by rw [h]; exact Sym2.mem_mk_right _ _⟩
      · have ha : a.1 < (B.map edgeSym).length := by simp
        have hb : b.1 < (B.map edgeSym).length := by simp
        have : (B.map edgeSym)[a.1]'ha = (B.map edgeSym)[b.1]'hb := by simpa using hab
        exact Fin.ext ((hnd.getElem_inj_iff).1 this)
    refine hle.trans ((Finset.card_union_le _ _).trans ?_)
    rw [SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.card_incidenceFinset_eq_degree]
    have h1 := hdeg e.1.1
    have h2 := hdeg e.1.2
    omega
  refine ⟨⟨⟨hwin, fun i => ⟨?_, ?_⟩⟩, hcov'⟩, hadj⟩
  · refine (Finset.card_le_card fun j hj => ?_).trans (hcard i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · refine (Finset.card_le_card fun j hj => ?_).trans (hcard i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2

/-- A layered sweep fires every edge. -/
theorem coversG_of_layeredSweep {n χ : ℕ} {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : LayeredSweep G χ B) :
    CoversG G B := fun u v huv => List.mem_map.1 (h.2.1 u v huv)

/-- A 2-design bound for a class of sweeps holds for every subclass. -/
theorem K2Tiled.anti {n q : ℕ} {Pw Pw' : List (Edge n) → Prop} {R₂ : ℝ → ℝ} (h : K2Tiled n q Pw R₂)
    (hP : ∀ B, Pw' B → Pw B) : K2Tiled n q Pw' R₂ :=
  fun ε' h0 h1 R M S hS hR => h ε' h0 h1 R M S (Tiled.mono hS hP) hR

/-- The logarithm of a two-copy bound at seed accuracy `(ε / (2nk))^A`, in units of `k log(2k) log(2nk/ε)`. -/
theorem headline_seed_log {n k : ℕ} {ε A : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 0 < A) :
    0 ≤ Real.log (n / (ε / (2 * n * k)) ^ A) ∧
      Real.log (n / (ε / (2 * n * k)) ^ A) ≤ (1 + A) * (k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ∧
      1 ≤ k * Real.log (2 * k) * Real.log (2 * n * k / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨h1, h2⟩ := headline_logs hk hn hε hε1
  set L := Real.log (2 * n * k / ε) with hL
  have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hLle : L ≤ k * Real.log (2 * k) * L := le_mul_of_one_le_left (by linarith) hkl
  have hnX : (n : ℝ) ≤ 2 * n * k / ε := by
    rw [le_div_iff₀ hε]
    have h := mul_le_mul_of_nonneg_left hε1 hn0.le
    have h' := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * n) (show (1 : ℝ) ≤ k by linarith)
    linarith only [h, h', hn0]
  have hln : Real.log n ≤ L := Real.log_le_log hn0 hnX
  have hln0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have e : Real.log (n / (ε / (2 * n * k)) ^ A) = Real.log n + A * L := by
    have hbase : 0 < ε / (2 * n * k) := by positivity
    rw [Real.log_div hn0.ne' (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase,
      show ε / (2 * n * k) = (2 * n * k / ε)⁻¹ by rw [inv_div], Real.log_inv, ← hL]
    ring
  have hAL : 0 ≤ A * L := mul_nonneg hA.le (by linarith)
  have hmain := mul_le_mul_of_nonneg_left hLle (show 0 ≤ 1 + A by linarith)
  rw [e]
  exact ⟨by linarith only [hln0, hAL], by linear_combination hln + hmain, le_trans (by linarith only [h2]) hLle⟩

/-- **`PeriodicProfileDesign` holds.** `SweepSharpDesign` is applied with `g = 2Δ`; the logarithm of the two-copy
count at the seed accuracy `ε⁴ / (160000 k⁶)` is absorbed in the step from `sweepC q (2Δ)` to `sweepC q (2Δ + 1)`. -/
theorem periodicProfileDesign : PeriodicProfileDesign := by
  intro q Δ hq k n χ ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hS hR
  have hΔ : 1 ≤ Δ := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact (hconn.preconnected.degree_pos_of_nontrivial ⟨0, by omega⟩).trans_le (hdeg _)
  refine sweepSharpDesign q (2 * Δ) hq (by omega) k n ε G (fun B => B = B₀) (boundaryR₂ Δ G) R M S hk hn hε hε1 hconn
    (fun B h => h ▸ graphSweep_of_layeredSweep hconn hdeg le_rfl hB)
    (K2Tiled.anti (K2Windows.tiled (profileK2 n q Δ G hn hq hconn hdeg))
      (fun B h => h ▸ coversG_of_layeredSweep hB)) hS ?_
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := headline_logs hk hn hε hε1
  have hA : Real.log (2 * n * k / ε) ≤ rowA k n ε :=
    le_mul_of_one_le_left (by linarith only [h2]) (one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) h1)
  set ε' := ε ^ 4 / (160000 * (k : ℝ) ^ 6) with hε'
  -- the logarithm of the two-copy count
  have hlog0 : 0 ≤ Real.log (2 * n / ε') := by
    refine Real.log_nonneg ?_
    rw [hε', le_div_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
    have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hk2])
    have h7 : 1 ≤ 2 * (n : ℝ) * (160000 * (k : ℝ) ^ 6) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hn2]) (by linarith only [h6])
    exact h4.trans h7
  have hlog : Real.log (2 * n / ε') ≤ 13 + 6 * Real.log (2 * n * k / ε) := by
    have hX : 2 * (n : ℝ) / ε' ≤ 2 ^ 18 * (2 * n * k / ε) ^ 6 := by
      have e : 2 * (n : ℝ) / ε' = 160000 * (2 * n * (k ^ 6 / ε ^ 4)) := by
        rw [hε']
        field_simp
      have e' : (2 * n * k / ε) ^ 6 = (2 * (n : ℝ)) ^ 6 * (k ^ 6 / ε ^ 6) := by
        rw [div_pow, mul_pow, mul_div_assoc]
      have h3 : 2 * (n : ℝ) ≤ (2 * n) ^ 6 := le_self_pow₀ (by linarith only [hn2]) (by norm_num)
      have h4 : (k : ℝ) ^ 6 / ε ^ 4 ≤ k ^ 6 / ε ^ 6 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one hε.le hε1 (by norm_num))
      have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
      rw [e, e']
      have h6 : 0 ≤ (2 * (n : ℝ)) ^ 6 * (k ^ 6 / ε ^ 6) := by positivity
      linarith only [h5, h6]
    have h := Real.log_le_log (by positivity) hX
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  have hW := boundarySum_nonneg G
  have hR0 : 0 ≤ boundaryR₂ Δ G ε' := by
    unfold boundaryR₂
    positivity
  have hceil := (Nat.ceil_lt_add_one hR0).le
  have hstep := mul_le_mul_of_nonneg_right (sweepC_add_le (q := q) (g := 2 * Δ) (by omega) (by omega))
    (show 0 ≤ rowA k n ε by linarith only [hA, h2])
  unfold boundaryR₂ at hceil ⊢
  linarith only [hR, hceil, hlog, hA, h2, hstep]

/-- **`PeriodicDesign` holds.** -/
theorem periodicDesign : PeriodicDesign := by
  intro q Δ χ hq
  have hCp : 0 < sweepC q (2 * Δ + 1) := sweepC_pos (by omega) (by omega)
  have Hp := periodicProfileDesign q Δ hq
  generalize sweepC q (2 * Δ + 1) = Cp at hCp Hp
  obtain ⟨C, A, hC, hA, H⟩ := sweepSharpDesignPoly q (2 * Δ + 1) hq (by omega)
  -- the two-copy bound in terms of `sweepPhi`
  obtain ⟨Cd, hCd, Hd⟩ : ∃ Cd : ℝ, 0 < Cd ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (B₀ : List (Edge n)), 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      K2Tiled n q (fun B => B = B₀) (fun ε => Cd * (sweepPhi q Δ G + Real.log ((n : ℝ) / ε))) := by
    by_cases hΔ : Δ ≤ q ^ 2 + 1
    · obtain ⟨Cd, hCd, Hd⟩ := diameterSweeps q Δ hq hΔ
      refine ⟨Cd, hCd, fun n G _ B₀ hn hconn hdeg hB => ?_⟩
      simp only [sweepPhi, ite_eq_left hΔ]
      exact K2Tiled.anti (Hd n G hn hconn hdeg) fun B h => h ▸ hB.firesOnce
    · obtain ⟨Cd, hCd, Hd⟩ := pathPowerK2 q Δ hq (by omega)
      refine ⟨Cd, hCd, fun n G _ B₀ hn hconn hdeg hB => ?_⟩
      simp only [sweepPhi, ite_eq_right hΔ]
      exact K2Tiled.anti (Hd n G hn hconn hdeg) fun B h => h ▸ ⟨coversG_of_layeredSweep hB, hB.1⟩
  set C₁ := max (48 * (Δ : ℝ)) Cp with hC₁
  set C₂ := max (2 * Cd) (C + 2 * Cd * (1 + A) + 2) with hC₂
  refine ⟨max C₁ C₂, lt_max_of_lt_left (lt_max_of_lt_right hCp), ?_⟩
  intro k n ε G _ B₀ R M S hk hn hε hε1 hconn hdeg hB hS hR
  obtain ⟨h0, h1, h2⟩ := headline_seed_log hk hn hε hε1 hA
  set L := (k : ℝ) * Real.log (2 * k) * Real.log (2 * n * k / ε) with hL
  have hL0 : 0 ≤ L := by linarith
  have hassoc : ∀ a : ℝ, a * k * Real.log (2 * k) * Real.log (2 * n * k / ε) = a * L := fun a => by
    rw [hL]
    ring
  have hW := boundarySum_nonneg G
  have hΦ : 0 ≤ sweepPhi q Δ G := by
    unfold sweepPhi
    split_ifs <;> positivity
  rcases _root_.le_total (boundarySum G) (sweepPhi q Δ G) with h | h
  · refine Hp k n χ ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS ?_
    change 48 * (Δ : ℝ) * boundarySum G + Cp * L ≤ R
    rw [min_eq_left h] at hR
    have a := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left C₁ C₂) : 48 * (Δ : ℝ) ≤ _) hW
    have b := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left C₁ C₂) : Cp ≤ max C₁ C₂) hL0
    linear_combination hR + a + b
  · refine H k n ε G (fun B => B = B₀) _ R M S hk hn hε hε1 hconn
      (fun B h => h ▸ graphSweep_of_layeredSweep hconn hdeg (by omega) hB) (Hd n G B₀ hn hconn hdeg hB) hS ?_
    rw [hassoc]
    rw [min_eq_right h] at hR
    set ε' := (ε / (2 * n * k)) ^ A
    have hR0 : 0 ≤ Cd * (sweepPhi q Δ G + Real.log (n / ε')) := mul_nonneg hCd.le (by linarith)
    have hceil := (Nat.ceil_lt_add_one hR0).le
    have a := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right C₁ C₂) : 2 * Cd ≤ max C₁ C₂) hΦ
    have b := mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right C₁ C₂) : C + 2 * Cd * (1 + A) + 2 ≤ max C₁ C₂) hL0
    have d := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Cd)
    linear_combination hR + a + b + d + 2 * hceil + 2 * h2

end StrongKDesign

end
