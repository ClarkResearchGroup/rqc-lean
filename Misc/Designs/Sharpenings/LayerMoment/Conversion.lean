import Designs.Graphs.EdgeColouring
import Designs.Strong.Additive.HigherMoments.Matchings.OneLayer
import Designs.Strong.Relative.Contraction
import Misc.Designs.Sharpenings.LayerMoment.LayerInvariance

/-!
# Relative error of a circuit whose first and last gates form layers of disjoint gates

Let `Φ` be the averaged channel of a gate list, `E` the global twirl, and `P₀`, `P₁` the twirls of two lists of disjoint
gates with `Φ P₀ = Φ = P₁ Φ`: the first and the last layer of the circuit. If `‖Φ X − E X‖ ≤ δ ‖X‖` in Hilbert–Schmidt norm
and `‖P_i Y‖² ≤ C ‖E Y‖²` for positive semidefinite `Y`, then `Φ` is within a factor `1 ± δ C` of `E` on positive matrices.

For a layer of `L` disjoint gates on `n` sites and `K ≤ k` copies, `C = q^(nk) · q^((n − 2L) k) · m_k^L`, where
`m_k = gateTraceMoment q k`. For `n = 2L` and `k = 2` this is `q^(2n)`; the general criterion
`strongRelLe_of_chanList_contraction` has `q^(2nk)` in its place.

## Proof

`⟨Z, Φ Y⟩ − ⟨E Z, E Y⟩ = ⟨P₁ Z, (Φ − E) P₀ Y⟩ ≤ δ ‖P₁ Z‖ ‖P₀ Y‖ ≤ δ C ‖E Z‖ ‖E Y‖`, and `relSandwich_of_hsRe` turns this into
the bound in the order of positive matrices. No power of the contraction is lost, because the two layers are part of `Φ`.

## Main results

* `layerAverage_le`: the constant `C` of a layer;
* `hsN_chanList_le_haarCE_of_pairwise`: `‖P Y‖² ≤ C ‖E Y‖²`;
* `chanList_sandwich_of_layers`: the conversion;
* **`strongRelLe_of_layers`**: strong relative error of the circuit.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe hsRe_sub_right hsRe_condExp)

variable {n q : ℕ}

/-- For a layer of `L` disjoint gates and `K ≤ k` copies, `k ≥ 2`: the constant of `hsN_chanList_ofFn_le_haarCE` is at most
`q^(nk) q^((n − 2L) k) m_k^L`. -/
theorem layerAverage_le (hq : 1 ≤ q) {p p' k L : ℕ} (hpk : p + p' ≤ k) (hk : 2 ≤ k) (hL : 2 * L ≤ n) (S : Fin L → Edge n)
    (hS : ∀ i j, i ≠ j → ¬ Touches (S i) (S j)) :
    (∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ ∂gateMeasure q L) *
        Fintype.card (PReg n q p p') ≤
      (q : ℝ) ^ (k * n) * ((q : ℝ) ^ ((n - 2 * L) * k) * gateTraceMoment q k ^ L) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold gateTraceMoment
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq1]
  have h1 := integral_norm_trace_layer p p' hq S hS
  have hm := integral_norm_trace_pow_mono (Fin q × Fin q) hpk hk
  have hm0 : 0 ≤ ∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p')
      ∂haar (Fin q × Fin q) := integral_nonneg fun u => pow_nonneg (norm_nonneg _) _
  generalize (∫ g, ‖(layerRep p p' S hS g : Matrix (PReg n q p p') (PReg n q p p') ℂ).trace‖ ∂gateMeasure q L) = M
    at h1 ⊢
  generalize (∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ (p + p')
    ∂haar (Fin q × Fin q)) = a at h1 hm hm0
  generalize (∫ u : UG (Fin q × Fin q), ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k
    ∂haar (Fin q × Fin q)) = b at hm ⊢
  have hQ : (0 : ℝ) < (((q : ℝ) ^ 2) ^ L) ^ (p + p') := by positivity
  have h2 : ((q : ℝ) ^ n) ^ (p + p') ≤ (((q : ℝ) ^ 2) ^ L) ^ (p + p') * (q : ℝ) ^ ((n - 2 * L) * k) := by
    have e : (q : ℝ) ^ n = ((q : ℝ) ^ 2) ^ L * (q : ℝ) ^ (n - 2 * L) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hL]
    rw [e, mul_pow, ← pow_mul (q : ℝ) (n - 2 * L)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (Nat.mul_le_mul_left _ hpk)) hQ.le
  have hab : a ^ L ≤ b ^ L := pow_le_pow_left₀ hm0 hm _
  have hM : M ≤ (q : ℝ) ^ ((n - 2 * L) * k) * b ^ L := by
    refine le_of_mul_le_mul_left ?_ hQ
    rw [h1, ← mul_assoc]
    exact mul_le_mul h2 hab (pow_nonneg hm0 _) (by positivity)
  have hcard : (Fintype.card (PReg n q p p') : ℝ) ≤ (q : ℝ) ^ (k * n) := card_preg_le hq hpk
  rw [mul_comm]
  have hb0 : 0 ≤ (q : ℝ) ^ ((n - 2 * L) * k) * b ^ L := mul_nonneg (by positivity) (pow_nonneg (hm0.trans hm) _)
  exact (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hcard hb0)

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **One layer on a positive matrix.** For a list `l` of pairwise disjoint gates and positive semidefinite `Y`,
`‖P Y‖² ≤ q^(nk) q^((n − 2L) k) m_k^L ‖E Y‖²`, where `L` is the number of gates and `p + p' ≤ k`, `k ≥ 2`. -/
theorem hsN_chanList_le_haarCE_of_pairwise (hq : 1 ≤ q) {k : ℕ} (hpk : p + p' ≤ k) (hk : 2 ≤ k) {l : List (Edge n)}
    (hl : l.Pairwise fun e f => ¬ Touches e f) (hL : 2 * l.length ≤ n)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : Y.PosSemidef) :
    hsN (chanList p p' α l Y) ≤
      (q : ℝ) ^ (k * n) * ((q : ℝ) ^ ((n - 2 * l.length) * k) * gateTraceMoment q k ^ l.length) *
          hsN (haarCE p p' α Y) := by
  have hS : ∀ i j, i ≠ j → ¬ Touches (l.get i) (l.get j) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.1 hl i j h
    · exact fun ht => List.pairwise_iff_get.1 hl j i h (touches_comm.1 ht)
  have h := hsN_chanList_ofFn_le_haarCE p p' α l.get hS hY
  rw [List.ofFn_get, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (layerAverage_le hq hpk hk hL l.get hS) (hsN_nonneg _))

/-- **From a Hilbert–Schmidt contraction to relative error, with the first and the last layer.** -/
theorem chanList_sandwich_of_layers {l l₀ l₁ : List (Edge n)} (h₁ : l₁.Pairwise fun e f => ¬ Touches e f)
    (hfirst : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      chanList p p' α l (chanList p p' α l₀ X) = chanList p p' α l X)
    (hlast : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      chanList p p' α l₁ (chanList p p' α l X) = chanList p p' α l X)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (chanList p p' α l X - haarCE p p' α X) ≤ δ ^ 2 * hsN X)
    (hC₀ : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, Y.PosSemidef →
      hsN (chanList p p' α l₀ Y) ≤ C * hsN (haarCE p p' α Y))
    (hC₁ : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, Y.PosSemidef →
      hsN (chanList p p' α l₁ Y) ≤ C * hsN (haarCE p p' α Y))
    {Ω : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hΩ : Ω.PosSemidef) :
    (chanList p p' α l Ω - ((1 - δ * C : ℝ) : ℂ) • haarCE p p' α Ω).PosSemidef ∧
      (((1 + δ * C : ℝ) : ℂ) • haarCE p p' α Ω - chanList p p' α l Ω).PosSemidef := by
  have hF := isCondExp_haarCE (n := n) (q := q) p p' α
  refine relSandwich_of_hsRe (M := chanList p p' α l) hF (fun _ hX => posSemidef_chanList p p' α l hX)
    (chanList_haarCE p p' α l) (fun _ _ X hA hB => chanList_mul_mul_of_haarCE_fixed p p' α l hA hB X)
    (fun Y Z hY hZ => ?_) hΩ
  have e0 := hsRe_condExp hF (chanList p p' α l₁ Z) (haarCE p p' α Y)
  rw [haarCE_chanList, hF.idem] at e0
  -- `⟨Z, Φ Y⟩ = ⟨P₁ Z, Φ P₀ Y⟩`
  have e2 : hsRe Z (chanList p p' α l Y) = hsRe (chanList p p' α l₁ Z) (chanList p p' α l (chanList p p' α l₀ Y)) := by
    have e3 := congrArg Complex.re (trace_chanList_adjoint l₁ h₁ Z (chanList p p' α l Y))
    rw [hlast] at e3
    rw [hfirst]
    exact e3
  have e1 : hsRe Z (chanList p p' α l Y) - hsRe (haarCE p p' α Z) (haarCE p p' α Y) =
      hsRe (chanList p p' α l₁ Z)
        (chanList p p' α l (chanList p p' α l₀ Y) - haarCE p p' α (chanList p p' α l₀ Y)) := by
    rw [hsRe_sub_right, haarCE_chanList, e0, e2]
  have h1 : hsNorm (chanList p p' α l (chanList p p' α l₀ Y) - haarCE p p' α (chanList p p' α l₀ Y)) ≤
      δ * hsNorm (chanList p p' α l₀ Y) := by
    rw [hsNorm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hδ (hsNorm_nonneg _), ?_⟩
    rw [mul_pow, hsNorm_sq]
    exact h _
  have hn : ∀ {A B : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}, hsN A ≤ C * hsN B → hsNorm A ≤ √C * hsNorm B :=
    fun hAB => by
      rw [hsNorm, hsNorm, ← Real.sqrt_mul hC]
      exact Real.sqrt_le_sqrt hAB
  have hYn := hn (hC₀ Y hY)
  have hZn := hn (hC₁ Z hZ)
  rw [e1]
  calc _ ≤ hsNorm (chanList p p' α l₁ Z) *
        hsNorm (chanList p p' α l (chanList p p' α l₀ Y) - haarCE p p' α (chanList p p' α l₀ Y)) := abs_re_trace_le _ _
    _ ≤ (√C * hsNorm (haarCE p p' α Z)) * (δ * (√C * hsNorm (haarCE p p' α Y))) :=
        mul_le_mul hZn (h1.trans (mul_le_mul_of_nonneg_left hYn hδ)) (hsNorm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))
    _ = δ * (√C * √C) * (hsNorm (haarCE p p' α Z) * hsNorm (haarCE p p' α Y)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hC]

variable {p p'}

/-- **Strong relative error of a circuit from its contraction and its first and last layers.** Let the gate list `l` begin
with the layer `l₀` and end with the layer `l₁` (`hfirst`, `hlast`). If its averaged channel contracts by `δ` in every
sector `p + p' ≤ k`, and `‖P_i Y‖² ≤ C ‖E Y‖²` for both layers and positive semidefinite `Y`, then the circuit has strong
relative error `ε` at order `k` for every `ε ≥ δ C`. -/
theorem strongRelLe_of_layers {k : ℕ} {ε δ C : ℝ} {l l₀ l₁ : List (Edge n)}
    (h₁ : l₁.Pairwise fun e f => ¬ Touches e f)
    (hfirst : ∀ (p p' : ℕ) (X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ),
      chanList p p' (PReg n q p p') l (chanList p p' (PReg n q p p') l₀ X) = chanList p p' (PReg n q p p') l X)
    (hlast : ∀ (p p' : ℕ) (X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ),
      chanList p p' (PReg n q p p') l₁ (chanList p p' (PReg n q p p') l X) = chanList p p' (PReg n q p p') l X)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ p p' : ℕ, p + p' ≤ k →
      ∀ X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
        hsN (chanList p p' (PReg n q p p') l X - haarCE p p' (PReg n q p p') X) ≤ δ ^ 2 * hsN X)
    (hC₀ : ∀ p p' : ℕ, p + p' ≤ k →
      ∀ Y : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ, Y.PosSemidef →
        hsN (chanList p p' (PReg n q p p') l₀ Y) ≤ C * hsN (haarCE p p' (PReg n q p p') Y))
    (hC₁ : ∀ p p' : ℕ, p + p' ≤ k →
      ∀ Y : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ, Y.PosSemidef →
        hsN (chanList p p' (PReg n q p p') l₁ Y) ≤ C * hsN (haarCE p p' (PReg n q p p') Y))
    (hε : δ * C ≤ ε) :
    StrongRelLe (lawAvg (q := q) l.get) k ε := by
  refine (strongRelLe_lawAvg_iff_circuitAvgC q l k ε).2 fun p p' hpk => ?_
  have hΩ := posSemidef_bellOmega (PReg n q p p')
  rw [secChoi_circuitAvgC, secChoi_haarAvgC]
  exact relBound_mono (posSemidef_haarCE p p' (PReg n q p p') hΩ) hε
    (chanList_sandwich_of_layers p p' (PReg n q p p') h₁ (hfirst p p') (hlast p p') hδ hC (h p p' hpk) (hC₀ p p' hpk)
      (hC₁ p p' hpk) hΩ)

end StrongKDesign

end
