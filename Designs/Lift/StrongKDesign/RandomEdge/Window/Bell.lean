import StrongKDesign.RandomEdge.Window.Defs
import StrongKDesign.Tools.BellDefect.Crossing
import StrongKDesign.Tools.BellDefect.LocalCompare
import StrongKDesign.Witness.K1
import StrongKDesign.Witness.PairWeight

/-!
# Region twirls of pair projectors, and the condition `BellCap`

Rows B1 to B4 of `Notes/wip/matched/LEAN_PLAN_WINDOW.md`. Sector `(r + 1, r' + 1)`, `Ω_S = latPair α S i j` for a fixed
pair `(i, j)`, `u_S = bellU q S = q^(−2|S|)`, `E_A = regionCE A`.

* **`win_regionCE_latPair`** (B1): for `S ⊆ A`, `E_A Ω_S = a · 1 + b · Ω_A` with `0 ≤ a ≤ u_S`, `0 ≤ b ≤ 1` and
  `a + b u_A = u_S`. On the two copies `i`, `j` of the sites of `A` the twirl is `U ⊗ Ū`, whose output is a combination
  of `1` and `Ω_A` (`mixTwirl11_eq`); the coefficients follow from `Ω_A Ω_S = Ω_A` and from the traces.
* `win_regionCE_latPair_gen`: for any `S`, `E_A Ω_S = a · Ω_{S∖A} + b · Ω_{S∪A}`, with `u_{S∩A}` in place of `u_S`.
* **`win_bellCap_gateCE`**, **`win_bellCap_regionCE`**, **`win_bellCap_gateMix`** (B2): gates, region twirls and their
  mixtures of mass one preserve `BellCap`. `win_cap_gateMix` is the version with mass `c` and an arbitrary bound.
* **`win_localPair_le`** (B3): pair weights at most `η` give local pairing weight at most `2 (r + 1)(r' + 1) η`.
* **`win_coarsen`** (B4): a coarse state whose pair weights on `A` and `Aᶜ` are at most `η` is `2 k² η`-close to a
  coarse positive definite state with `BellCap`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q k r r' : ℕ}

/-! ## The twirl of a region on two copies -/

section TwoCopies

theorem win_embedRegion_eq_submatrix (A : Finset (Fin n)) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) :
    embedRegion A u = (u ⊗ₖ (1 : Matrix ({s // s ∉ A} → Fin q) ({s // s ∉ A} → Fin q) ℂ)).submatrix
      (pairRegionSplit A) (pairRegionSplit A) := by
  ext x y
  have h : ((pairRegionSplit (q := q) A x).2 = (pairRegionSplit A y).2) ↔ AgreeOff A x y := by
    simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
    rfl
  rw [submatrix_apply, kroneckerMap_apply, one_apply]
  simp only [embedRegion, Matrix.of_apply]
  by_cases hA : AgreeOff A x y
  · rw [ite_eq_left hA, ite_eq_left (h.2 hA), mul_one]
    rfl
  · rw [ite_eq_right hA, ite_eq_right (mt h.1 hA), mul_zero]

theorem win_kron_conj_embedRegion (A : Finset (Fin n)) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) :
    embedRegion A u ⊗ₖ (embedRegion A u).map star =
      ((u ⊗ₖ u.map star) ⊗ₖ (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A)) := by
  rw [win_embedRegion_eq_submatrix]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [splitPair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, map_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : (pairRegionSplit A x).2 = (pairRegionSplit A x').2 <;>
    by_cases h2 : (pairRegionSplit A y).2 = (pairRegionSplit A y').2 <;> simp [h1, h2]

/-- `Ω_S` for `S ⊆ A` on the two copies of the sites of `A`. -/
def winSub (q : ℕ) (S A : Finset (Fin n)) :
    Matrix ((↥A → Fin q) × (↥A → Fin q)) ((↥A → Fin q) × (↥A → Fin q)) ℂ :=
  Matrix.of fun x y => if ((∀ t : ↥A, t.1 ∈ S → x.1 t = x.2 t) ∧ (∀ t : ↥A, t.1 ∈ S → y.1 t = y.2 t)) ∧
      ((∀ t : ↥A, t.1 ∉ S → x.1 t = y.1 t) ∧ (∀ t : ↥A, t.1 ∉ S → x.2 t = y.2 t))
    then (Fintype.card ({t // t ∈ S} → Fin q) : ℂ)⁻¹ else 0

theorem win_forall_not_mem_iff {S A : Finset (Fin n)} (hS : S ⊆ A) (a c : Reg n q) :
    (∀ t ∉ S, a t = c t) ↔ (∀ t : ↥A, t.1 ∉ S → a t.1 = c t.1) ∧ ∀ t ∉ A, a t = c t := by
  refine ⟨fun h => ⟨fun t ht => h t.1 ht, fun t ht => h t fun h' => ht (hS h')⟩, fun h t ht => ?_⟩
  by_cases hA : t ∈ A
  · exact h.1 ⟨t, hA⟩ ht
  · exact h.2 t hA

theorem win_regionEpr_eq {S A : Finset (Fin n)} (hS : S ⊆ A) :
    regionEpr (q := q) S = (winSub q S A ⊗ₖ (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hin : ∀ u v : Reg n q, (∀ t ∈ S, u t = v t) ↔ ∀ t : ↥A, t.1 ∈ S → u t.1 = v t.1 := fun u v =>
    ⟨fun h t ht => h t.1 ht, fun h t ht => h ⟨t, hS ht⟩ ht⟩
  have hout : ∀ u v : Reg n q, ((pairRegionSplit (q := q) A u).2 = (pairRegionSplit A v).2) ↔ ∀ t ∉ A, u t = v t :=
    fun u v => by simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  rw [regionEpr_apply]
  simp only [win_forall_not_mem_iff hS, hin]
  simp only [splitPair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq, hout, winSub, Matrix.of_apply]
  rw [mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr (by simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply]; tauto) rfl rfl

end TwoCopies

section Bell

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## B1: the region twirl of a pair projector -/

/-- The region twirl of a pair projector is the `U ⊗ Ū` twirl of the two copies of the sites of `A`. -/
theorem win_regionCE_latPair_eq {S A : Finset (Fin n)} {N : Matrix ((↥A → Fin q) × (↥A → Fin q))
    ((↥A → Fin q) × (↥A → Fin q)) ℂ} (hN : regionEpr (q := q) S =
      (N ⊗ₖ (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A))) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    regionCE (q := q) (r + 1) (r' + 1) α A (latPair α S i j) =
      ((mixTwirl11 N ⊗ₖ (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A)) ⊗ₖ
        (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j) := by
  have hR : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
      ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix (pairSplit α i j)
        (pairSplit α i j) := fun U => by
    rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hb : ∀ u : UG (↥A → Fin q),
      (parRep r r' (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) *
        (parRep r r' (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ))ᴴ = 1 :=
    fun u => Rqc.mul_conjTranspose_self_of_mem_unitaryGroup
      (parRep_kron_one_mem r r' α (embedRegion_mem_unitary A u.2))
  have h1 : regionCE (q := q) (r + 1) (r' + 1) α A (latPair α S i j) =
      (mint (haar (↥A → Fin q)) (fun u : UG (↥A → Fin q) =>
        (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) ⊗ₖ
          (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)).map star) * regionEpr S *
        (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) ⊗ₖ
          (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)).map star)ᴴ) ⊗ₖ
        (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j) := by
    show mint (haar (↥A → Fin q)) (fun u : UG (↥A → Fin q) =>
        (parRep (r + 1) (r' + 1) (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ
          (1 : Matrix α α ℂ)) * latPair α S i j *
        (parRep (r + 1) (r' + 1) (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) ⊗ₖ
          (1 : Matrix α α ℂ))ᴴ) = _
    simp_rw [hR]
    exact mint_conj_submatrix_kron_one _ (pairSplit α i j) _ _ hb (regionEpr S)
  have h2 : mint (haar (↥A → Fin q)) (fun u : UG (↥A → Fin q) =>
        (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) ⊗ₖ
          (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)).map star) * regionEpr S *
        (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) ⊗ₖ
          (embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)).map star)ᴴ) =
      (mixTwirl11 N ⊗ₖ (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A)) := by
    rw [hN]
    simp_rw [win_kron_conj_embedRegion]
    exact mint_conj_submatrix_kron_one _ (splitPair (pairRegionSplit A)) _ (fun _ => 1) (fun _ => by simp) _
  rw [h1, h2]

theorem win_two_le_card (hq : 2 ≤ q) {A : Finset (Fin n)} (hA : A.Nonempty) : 2 ≤ Fintype.card (↥A → Fin q) := by
  have hcard : Fintype.card (↥A → Fin q) = q ^ A.card := card_region A
  rw [hcard]
  calc 2 ≤ q := hq
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ A.card := Nat.pow_le_pow_right (by omega) hA.card_pos

/-- `E_A Ω_A = Ω_A`. -/
theorem win_regionCE_latPair_self (hq : 2 ≤ q) {A : Finset (Fin n)} (hA : A.Nonempty) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : regionCE (q := q) (r + 1) (r' + 1) α A (latPair α A i j) = latPair α A i j := by
  have hd := win_two_le_card hq hA
  have hD0 : (Fintype.card (↥A → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card (↥A → Fin q) ≠ 0 by omega)
  have hD2 : (Fintype.card (↥A → Fin q) : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : Fintype.card (↥A → Fin q) ^ 2 = 1 := by
      exact_mod_cast (show (Fintype.card (↥A → Fin q) : ℂ) ^ 2 = 1 by linear_combination h)
    nlinarith
  have hN : regionEpr (q := q) A = (((Fintype.card (↥A → Fin q) : ℂ)⁻¹ • eprOp (↥A → Fin q)) ⊗ₖ
      (1 : Matrix (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q))
        (({s // s ∉ A} → Fin q) × ({s // s ∉ A} → Fin q)) ℂ)).submatrix
        (splitPair (pairRegionSplit A)) (splitPair (pairRegionSplit A)) := by
    rw [smul_kronecker]
    rfl
  have hT : mixTwirl11 ((Fintype.card (↥A → Fin q) : ℂ)⁻¹ • eprOp (↥A → Fin q)) =
      (Fintype.card (↥A → Fin q) : ℂ)⁻¹ • eprOp (↥A → Fin q) := by
    rw [mixTwirl11_eq hd, Matrix.mul_smul, trace_smul, trace_smul, eprOp_mul_eprOp, trace_smul, trace_eprOp,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    generalize (Fintype.card (↥A → Fin q) : ℂ) = D at hD0 hD2 ⊢
    have h1 : (D ^ 2 - 1)⁻¹ * (D⁻¹ * D - D⁻¹ * (D * D) / D) = 0 := by
      field_simp
      ring
    have h2 : (D ^ 2 - 1)⁻¹ * (D⁻¹ * (D * D) - D⁻¹ * D / D) = D⁻¹ := by
      field_simp
    rw [h1, h2, zero_smul, zero_add]
  rw [win_regionCE_latPair_eq hN, hT, ← hN]
  rfl

/-- For `S ⊆ A` the output is a combination of `1` and `Ω_A`. -/
theorem win_regionCE_latPair_aux (hq : 2 ≤ q) {S A : Finset (Fin n)} (hS : S ⊆ A) (hA : A.Nonempty) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : ∃ x y : ℂ, regionCE (q := q) (r + 1) (r' + 1) α A (latPair α S i j) =
      x • (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) + y • latPair α A i j := by
  have hd := win_two_le_card hq hA
  have hD0 : (Fintype.card (↥A → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (show Fintype.card (↥A → Fin q) ≠ 0 by omega)
  rw [win_regionCE_latPair_eq (win_regionEpr_eq hS), mixTwirl11_eq hd]
  generalize ((Fintype.card (↥A → Fin q) : ℂ) ^ 2 - 1)⁻¹ * ((winSub q S A).trace -
    (eprOp (↥A → Fin q) * winSub q S A).trace / (Fintype.card (↥A → Fin q) : ℂ)) = x
  generalize ((Fintype.card (↥A → Fin q) : ℂ) ^ 2 - 1)⁻¹ * ((eprOp (↥A → Fin q) * winSub q S A).trace -
    (winSub q S A).trace / (Fintype.card (↥A → Fin q) : ℂ)) = y
  refine ⟨x, y * (Fintype.card (↥A → Fin q) : ℂ), ?_⟩
  have h3 : splitEprOp (pairRegionSplit (q := q) A) = (Fintype.card (↥A → Fin q) : ℂ) • regionEpr A := by
    rw [regionEpr, smul_smul]
    erw [mul_inv_cancel₀ hD0]
    rw [one_smul]
  rw [add_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one, submatrix_smul_one_add_smul]
  show ((x • 1 + y • splitEprOp (pairRegionSplit (q := q) A)) ⊗ₖ
    (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j) = _
  rw [h3, smul_smul, add_kronecker, smul_kronecker, smul_kronecker, one_kronecker_one, submatrix_smul_one_add_smul]
  rfl

theorem win_bellU_pos (hq : 1 ≤ q) (S : Finset (Fin n)) : 0 < bellU q S := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold bellU
  positivity

theorem win_bellU_union {S S' : Finset (Fin n)} (hd : Disjoint S S') :
    bellU q (S ∪ S') = bellU q S * bellU q S' := by
  unfold bellU
  rw [Finset.card_union_of_disjoint hd, pow_add, mul_pow, mul_inv]

/-- `tr Ω_S = u_S · dim`. -/
theorem win_trace_latPair (hq : 1 ≤ q) (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α S i j).trace =
      (bellU q S : ℂ) * (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℂ) := by
  rw [← (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α S).trace, latIndepCE_latPair hq, trace_smul, trace_one,
    smul_eq_mul, bellU]
  push_cast
  rfl

/-- `Ω_A Ω_S = Ω_A` for `S ⊆ A`. -/
theorem win_latPair_mul_of_subset (hq : 1 ≤ q) {S A : Finset (Fin n)} (hS : S ⊆ A) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : latPair (q := q) α A i j * latPair α S i j = latPair α A i j := by
  have h : latPair (q := q) α A i j = latPair α (A \ S) i j * latPair α S i j := by
    rw [latPair_mul_of_disjoint hq Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hS]
  rw [h, Matrix.mul_assoc, latPair_mul_self α hq]

/-- **B1.** For `S ⊆ A`, `E_A Ω_S = a · 1 + b · Ω_A`, `0 ≤ a ≤ u_S`, `0 ≤ b ≤ 1`, `a + b u_A = u_S`. -/
theorem win_regionCE_latPair (hq : 2 ≤ q) {S A : Finset (Fin n)} (hS : S ⊆ A) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ bellU q S ∧ 0 ≤ b ∧ b ≤ 1 ∧ a + b * bellU q A = bellU q S ∧
      regionCE (q := q) (r + 1) (r' + 1) α A (latPair α S i j) =
        (a : ℂ) • (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) +
          (b : ℂ) • latPair α A i j := by
  have hq1 : 1 ≤ q := by omega
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · obtain rfl := Finset.subset_empty.1 hS
    refine ⟨0, 1, le_rfl, (win_bellU_pos hq1 _).le, zero_le_one, le_rfl, by ring, ?_⟩
    rw [latPair_empty hq1, hE.map_one]
    simp
  have huS := win_bellU_pos hq1 S
  have huA := win_bellU_pos hq1 A
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (1 : ℝ) < (q : ℝ) ^ A.card := one_lt_pow₀ (by linarith) hA.card_pos.ne'
  have huA1 : bellU q A < 1 := by
    unfold bellU
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hpow two_ne_zero)
  have huSA : bellU q A ≤ bellU q S := by
    unfold bellU
    have h0 : (0 : ℝ) < (q : ℝ) ^ S.card := pow_pos (by linarith) _
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ h0.le (pow_le_pow_right₀ (by linarith) (Finset.card_le_card hS)) 2)
  have huS1 : bellU q S ≤ 1 := by
    unfold bellU
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by linarith)))
  have h1A : 0 < 1 - bellU q A := by linarith
  set a : ℝ := (bellU q S - bellU q A) / (1 - bellU q A) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) h1A.le
  have haS : a ≤ bellU q S := by
    rw [ha, div_le_iff₀ h1A]
    nlinarith
  have hab : a + (1 - a) * bellU q A = bellU q S := by
    rw [ha]
    field_simp
    ring
  refine ⟨a, 1 - a, ha0, haS, by linarith, by linarith, hab, ?_⟩
  rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with hemp | hne
  · exact Matrix.ext fun z => hemp.elim z
  have hN : (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have huA' : (bellU q A : ℂ) ≠ 0 := by exact_mod_cast huA.ne'
  have h1A' : (1 : ℂ) - (bellU q A : ℂ) ≠ 0 := by exact_mod_cast h1A.ne'
  have hfix := win_regionCE_latPair_self (α := α) hq hA i j
  obtain ⟨x, y, h⟩ := win_regionCE_latPair_aux (α := α) hq hS hA i j
  -- the coefficients from two identities: the trace and the product with `Ω_A`
  have h1 : x + y * (bellU q A : ℂ) = (bellU q S : ℂ) := by
    have ht := congrArg Matrix.trace h
    rw [hE.trace, trace_add, trace_smul, trace_smul, trace_one, win_trace_latPair hq1, win_trace_latPair hq1,
      smul_eq_mul, smul_eq_mul] at ht
    refine mul_right_cancel₀ hN ?_
    rw [ht]
    ring
  have h2 := hE.mul_left (latPair α A i j) (latPair α S i j)
  rw [hfix, win_latPair_mul_of_subset hq1 hS, hfix, h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, latPair_mul_self α hq1, ← add_smul] at h2
  have h3 : x + y = 1 := by
    have h4 := congrArg Matrix.trace h2
    rw [trace_smul, smul_eq_mul, win_trace_latPair hq1] at h4
    exact mul_right_cancel₀ (mul_ne_zero huA' hN) (h4.symm.trans (one_mul _).symm)
  have hx : x = (a : ℂ) := by
    have h5 : (a : ℂ) + (1 - (a : ℂ)) * (bellU q A : ℂ) = (bellU q S : ℂ) := by exact_mod_cast hab
    refine mul_right_cancel₀ h1A' ?_
    linear_combination h1 - h5 - (bellU q A : ℂ) * h3
  have hy : y = ((1 - a : ℝ) : ℂ) := by
    push_cast
    linear_combination h3 - hx
  rw [h, hx, hy]

/-- **B1, any two site sets**: `E_A Ω_S = a · Ω_{S∖A} + b · Ω_{S∪A}`. -/
theorem win_regionCE_latPair_gen (hq : 2 ≤ q) (S A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ bellU q (S ∩ A) ∧ 0 ≤ b ∧ b ≤ 1 ∧ a + b * bellU q A = bellU q (S ∩ A) ∧
      regionCE (q := q) (r + 1) (r' + 1) α A (latPair α S i j) =
        (a : ℂ) • latPair α (S \ A) i j + (b : ℂ) • latPair α (S ∪ A) i j := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨a, b, h1, h2, h3, h4, h5, h⟩ := win_regionCE_latPair (α := α) hq (Finset.inter_subset_right (s₁ := S)) i j
  refine ⟨a, b, h1, h2, h3, h4, h5, ?_⟩
  have hsplit : latPair (q := q) α S i j = latPair α (S \ A) i j * latPair α (S ∩ A) i j := by
    rw [latPair_mul_of_disjoint hq1 (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
  have hc : InRepCommutant ((parRepA (n := n) (q := q) (r + 1) (r' + 1) α).comp (regionRep A))
      (latPair α (S \ A) i j) := fun u =>
    ((actsOn_parRepA_regionRep (r + 1) (r' + 1) α A u).commute_of_disjoint Finset.disjoint_sdiff
      (actsOn_latPair hq1 (S \ A) i j)).eq
  have hm : regionCE (q := q) (r + 1) (r' + 1) α A (latPair α (S \ A) i j * latPair α (S ∩ A) i j) =
      latPair α (S \ A) i j * regionCE (r + 1) (r' + 1) α A (latPair α (S ∩ A) i j) :=
    groupTwirl_mul_left _ hc _
  rw [hsplit, hm, h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    latPair_mul_of_disjoint hq1 Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]

/-! ## B2: mixtures of gates and region twirls preserve `BellCap` -/

/-- `tr((a X + b Y) σ) = a tr(X σ) + b tr(Y σ)` for real `a`, `b`. -/
theorem win_re_trace_combo {ι : Type*} [Fintype ι] (a b : ℝ) (X Y σ : Matrix ι ι ℂ) :
    ((((a : ℂ) • X + (b : ℂ) • Y) * σ).trace).re = a * (X * σ).trace.re + b * (Y * σ).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, Complex.add_re,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem win_cap_gateCE (hq : 2 ≤ q) (e : Edge n) {K : ℝ}
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (h : ∀ S i j, (latPair (q := q) α S i j * σ).trace.re ≤ K * bellU q S) (S : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : (latPair (q := q) α S i j * gateCE (r + 1) (r' + 1) α e σ).trace.re ≤ K * bellU q S := by
  have hE := isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e
  rw [← hE.trace_mul]
  have e1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
  have fin : ∀ (A B : Finset (Fin n)), ((q : ℝ) ^ 2 + 1)⁻¹ * bellU q A + ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) * bellU q B
      = bellU q S → ((q : ℝ) ^ 2 + 1)⁻¹ * (latPair α A i j * σ).trace.re +
        ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) * (latPair α B i j * σ).trace.re ≤ K * bellU q S := by
    intro A B hAB
    have h1 := mul_le_mul_of_nonneg_left (h A i j) (show 0 ≤ ((q : ℝ) ^ 2 + 1)⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_left (h B i j) (show 0 ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) by positivity)
    rw [← hAB]
    linarith
  by_cases hx : e.1.1 ∈ S <;> by_cases hy : e.1.2 ∈ S
  · rw [gateCE_latPair_of_subset α hq e hx hy]; exact h S i j
  · rw [gateCE_latPair_cross α hq e hx hy, e1, e2, win_re_trace_combo]
    exact fin _ _ (by apply Complex.ofReal_injective; push_cast; exact bellU_cross (q := q) (by omega) hx hy)
  · rw [gateCE_latPair_cross' α hq e hy hx, e1, e2, win_re_trace_combo]
    exact fin _ _ (by apply Complex.ofReal_injective; push_cast; exact bellU_cross (q := q) (by omega) hy hx)
  · rw [gateCE_latPair_of_not_mem α (by omega) e hx hy]; exact h S i j

theorem win_cap_regionCE (hq : 2 ≤ q) (A : Finset (Fin n)) {K : ℝ}
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (h : ∀ S i j, (latPair (q := q) α S i j * σ).trace.re ≤ K * bellU q S) (S : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : (latPair (q := q) α S i j * regionCE (r + 1) (r' + 1) α A σ).trace.re ≤ K * bellU q S := by
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  obtain ⟨a, b, ha, -, hb, -, hab, hX⟩ := win_regionCE_latPair_gen (α := α) hq S A i j
  rw [← hE.trace_mul, hX, win_re_trace_combo]
  have h1 := mul_le_mul_of_nonneg_left (h (S \ A) i j) ha
  have h2 := mul_le_mul_of_nonneg_left (h (S ∪ A) i j) hb
  have h3 : bellU q (S ∪ A) = bellU q (S \ A) * bellU q A := by
    rw [← win_bellU_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  have h4 : bellU q S = bellU q (S \ A) * bellU q (S ∩ A) := by
    rw [← win_bellU_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
  rw [h3] at h2
  rw [h4, ← hab]
  linarith

/-- A mixture of mass `c` multiplies the bound on the pair weights by `c`. -/
theorem win_cap_gateMix (hq : 2 ≤ q) {c : ℝ} {a : WinAlg n} (ha : GateMix c a) : ∀ {K : ℝ}
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ},
    (∀ S i j, (latPair (q := q) α S i j * σ).trace.re ≤ K * bellU q S) →
    ∀ S i j, (latPair (q := q) α S i j * winEv q (r + 1) (r' + 1) α a σ).trace.re ≤ c * K * bellU q S := by
  induction ha with
  | zero => intro K σ _ S i j; simp
  | one => intro K σ h S i j; rw [winEv_one_apply, one_mul]; exact h S i j
  | gate e => intro K σ h S i j; rw [winEv_winG, one_mul]; exact win_cap_gateCE hq e h S i j
  | region A => intro K σ h S i j; rw [winEv_winR, one_mul]; exact win_cap_regionCE hq A h S i j
  | smul ht _ ih =>
    intro K σ h S i j
    rw [winEv_smul_apply, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ih h S i j).trans_eq (mul_assoc _ _ _)) ht
  | add _ _ h1 h2 =>
    intro K σ h S i j
    rw [winEv_add_apply, Matrix.mul_add, trace_add, Complex.add_re, add_mul, add_mul]
    exact add_le_add (h1 h S i j) (h2 h S i j)
  | mul _ _ h1 h2 =>
    intro K σ h S i j
    rw [winEv_mul_apply]
    exact (h1 (h2 h) S i j).trans_eq (by ring)

/-- **B2 for gates.** -/
theorem win_bellCap_gateCE (hq : 2 ≤ q) {p p' : ℕ} (e : Edge n)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (h : BellCap σ) : BellCap (gateCE p p' α e σ) := by
  rcases p with _ | r
  · trivial
  rcases p' with _ | r'
  · trivial
  intro S i j
  have := win_cap_gateCE (K := 1) hq e (fun S i j => (h S i j).trans_eq (one_mul _).symm) S i j
  rwa [one_mul] at this

/-- **B2 for region twirls.** -/
theorem win_bellCap_regionCE (hq : 2 ≤ q) {p p' : ℕ} (S : Finset (Fin n))
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (h : BellCap σ) : BellCap (regionCE p p' α S σ) := by
  rcases p with _ | r
  · trivial
  rcases p' with _ | r'
  · trivial
  intro S' i j
  have := win_cap_regionCE (K := 1) hq S (fun S i j => (h S i j).trans_eq (one_mul _).symm) S' i j
  rwa [one_mul] at this

/-- **B2 for mixtures of mass one.** -/
theorem win_bellCap_gateMix (hq : 2 ≤ q) {p p' : ℕ} {a : WinAlg n} (ha : GateMix 1 a)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (h : BellCap σ) : BellCap (winEv q p p' α a σ) := by
  rcases p with _ | r
  · trivial
  rcases p' with _ | r'
  · trivial
  intro S i j
  have := win_cap_gateMix (K := 1) hq ha (fun S i j => (h S i j).trans_eq (one_mul _).symm) S i j
  rwa [one_mul, one_mul] at this

/-! ## B3: the local pairing weight -/

/-- **B3**: a bound on the partial pair weights bounds the local pairing weight; `η = bellU q B` under `BellCap`. -/
theorem win_localPair_le (hq : 2 ≤ q) {B : Finset (Fin n)} (hB : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosSemidef) {η : ℝ}
    (h : ∀ i j, (latPair (q := q) α B i j * σ).trace.re ≤ η) :
    (localPairProj B (r + 1) (r' + 1) α * σ).trace.re ≤ 2 * (((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ)) * η := by
  have hq1 : 1 ≤ q := by omega
  have ha := pairAlpha_ge_half hB
  have hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1) := by linarith
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha
      _ = 2 := by norm_num
  have hη : 0 ≤ η := (Rqc.re_trace_mul_nonneg (posSemidef_latPair α hq1 B 0 0) hσ).trans (h 0 0)
  have hd := pairDominated_localPairProj (α := α) (r := r) (r' := r') hq1 B hα
  unfold PairDominated at hd
  have h1 := Rqc.re_trace_mul_nonneg hd hσ
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at h1
  have h2 : ((∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α B i j) * σ).trace.re ≤
      ((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ) * η := by
    simp only [Finset.sum_mul, trace_sum, Complex.re_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
    simp [mul_assoc]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hα).le
  have h4 := mul_le_mul_of_nonneg_right hinv
    (show 0 ≤ ((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ) * η by positivity)
  linarith

/-! ## B4: a coarse state with small pair weights is close to a coarse state with `BellCap` -/

/-- For an orthogonal projection `P` that commutes with `σ ⪰ 0`, `P σ ⪰ 0`. -/
theorem win_posSemidef_proj_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P σ : Matrix ι ι ℂ} (hP : Pᴴ = P)
    (hPP : P * P = P) (hσ : σ.PosSemidef) (hc : P * σ = σ * P) : (P * σ).PosSemidef := by
  have h := hσ.mul_mul_conjTranspose_same P
  rwa [hP, hc, Matrix.mul_assoc, hPP, ← hc] at h

/-- `0 ≤ re tr(M X) ≤ re tr X` for `0 ≤ M ≤ 1`, `X ⪰ 0`. -/
theorem win_re_trace_effect {ι : Type*} [Fintype ι] [DecidableEq ι] {M X : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (M * X).trace.re ∧ (M * X).trace.re ≤ X.trace.re := by
  refine ⟨Rqc.re_trace_mul_nonneg hM hX, ?_⟩
  have := Rqc.re_trace_mul_nonneg hM1 hX
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at this
  linarith

/-- **B4.** A coarse state whose pair weights on `A` and `Aᶜ` are at most `η` is `2 k² η`-close to a coarse positive
definite state with `BellCap`: project onto "no pair on `A`, no pair on `Aᶜ`" and fill up with the maximally mixed
state. -/
theorem win_coarsen (hq : 2 ≤ q) (hk : (r + 1) + (r' + 1) ≤ k) {A : Finset (Fin n)} (hA : 2 * k ≤ q ^ A.card)
    (hA' : 2 * k ≤ q ^ Aᶜ.card) {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hc : Coarse A σ) {η : ℝ} (hη : 0 < η)
    (h : ∀ i j, (latPair (q := q) α A i j * σ).trace.re ≤ η)
    (h' : ∀ i j, (latPair (q := q) α Aᶜ i j * σ).trace.re ≤ η) :
    ∃ σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ₀.PosDef ∧ σ₀.trace.re = 1 ∧ Coarse A σ₀ ∧ BellCap σ₀ ∧
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ, M.PosSemidef →
        (1 - M).PosSemidef → |(M * σ).trace.re - (M * σ₀).trace.re| ≤ 2 * (k : ℝ) ^ 2 * η := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨hσ0, htr⟩ := hσ
  obtain ⟨hcA, hcA'⟩ := hc
  have hdis : Disjoint A Aᶜ := disjoint_compl_right
  have hEA := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A
  have hEA' := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α Aᶜ
  -- the two projectors commute with the state
  set Q := latQ (q := q) (r + 1) (r' + 1) α A with hQdef
  set Q' := latQ (q := q) (r + 1) (r' + 1) α Aᶜ with hQdef'
  have hQh : Qᴴ = Q := conjTranspose_latQ _ _ _ _
  have hQh' : Q'ᴴ = Q' := conjTranspose_latQ _ _ _ _
  have hQQ : Q * Q = Q := latQ_mul_self _ _ _ _
  have hQQ' : Q' * Q' = Q' := latQ_mul_self _ _ _ _
  have hQQc : Q * Q' = Q' * Q := (commute_latQ_of_disjoint hdis (actsOn_latQ (r + 1) (r' + 1) α A)).eq
  have hQσ : Q * σ = σ * Q := by
    have := latQ_mul_regionCE_of_subset (q := q) (r + 1) (r' + 1) α hq1 (Finset.Subset.refl A) σ
    rwa [hcA] at this
  have hQσ' : Q' * σ = σ * Q' := by
    have := latQ_mul_regionCE_of_subset (q := q) (r + 1) (r' + 1) α hq1 (Finset.Subset.refl Aᶜ) σ
    rwa [hcA'] at this
  have hP : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ]; simp
  have hP' : (1 - Q') * (1 - Q') = 1 - Q' := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ']; simp
  have hPh : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hPh' : (1 - Q')ᴴ = 1 - Q' := by rw [conjTranspose_sub, conjTranspose_one, hQh']
  set Y := Q * σ with hY
  set Z := Q' * Y with hZ
  have hQY' : Q' * Y = Y * Q' := by
    rw [hY, ← Matrix.mul_assoc, ← hQQc, Matrix.mul_assoc, hQσ', ← Matrix.mul_assoc]
  have hY0 : Y.PosSemidef := win_posSemidef_proj_mul hQh hQQ hσ0 hQσ
  have hZ0 : Z.PosSemidef := win_posSemidef_proj_mul hQh' hQQ' hY0 hQY'
  have hW0 : (σ - Y).PosSemidef := by
    have : σ - Y = (1 - Q) * σ := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [this]
    exact win_posSemidef_proj_mul hPh hP hσ0 (by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← hQσ, Matrix.one_mul, Matrix.mul_one])
  have hW0' : (Y - Z).PosSemidef := by
    have : Y - Z = (1 - Q') * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [this]
    exact win_posSemidef_proj_mul hPh' hP' hY0 (by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← hQY', Matrix.one_mul, Matrix.mul_one])
  have hPP'0 : (1 - Q').PosSemidef := Rqc.posSemidef_of_proj hPh' hP'
  -- the lost weight
  set z := Z.trace.re with hz
  have hz0 : 0 ≤ z := (Complex.nonneg_iff.1 hZ0.trace_nonneg).1
  have hkR : (2 : ℝ) * (((r + 1 : ℕ) : ℝ) * ((r' + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 / 2 := by
    have h1 : ((r + 1 : ℕ) : ℝ) + ((r' + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg (((r + 1 : ℕ) : ℝ) - ((r' + 1 : ℕ) : ℝ)), mul_self_le_mul_self (add_nonneg h2 h3) h1]
  have hw1 : ((1 - Q) * σ).trace.re ≤ (k : ℝ) ^ 2 / 2 * η :=
    (win_localPair_le (α := α) hq (B := A) (by omega) hσ0 h).trans (mul_le_mul_of_nonneg_right hkR hη.le)
  have hw2 : ((1 - Q') * σ).trace.re ≤ (k : ℝ) ^ 2 / 2 * η :=
    (win_localPair_le (α := α) hq (B := Aᶜ) (by omega) hσ0 h').trans (mul_le_mul_of_nonneg_right hkR hη.le)
  have hw3 := Rqc.re_trace_mul_nonneg hPP'0 hW0
  have hzw : 1 - z ≤ (k : ℝ) ^ 2 * η := by
    have e1 : Z.trace.re = σ.trace.re - ((1 - Q) * σ).trace.re - ((1 - Q') * σ).trace.re +
        ((1 - Q') * (σ - Y)).trace.re := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, trace_sub, Complex.sub_re]
      rw [← hZ, ← hY]
      ring
    rw [htr] at e1
    linarith
  have hz1 : z ≤ 1 := by
    have h1 := (Complex.nonneg_iff.1 hW0.trace_nonneg).1
    have h2 := (Complex.nonneg_iff.1 hW0'.trace_nonneg).1
    rw [trace_sub, Complex.sub_re] at h1 h2
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkη : 0 < (k : ℝ) ^ 2 * η := by positivity
  set δ : ℝ := min 1 ((k : ℝ) ^ 2 * η) with hδ
  have hδ0 : 0 < δ := lt_min one_pos hkη
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (k : ℝ) ^ 2 * η := min_le_right _ _
  -- the maximally mixed state
  set N : ℝ := (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast card_pos_of_re_trace htr
  set c : ℝ := (1 - (1 - δ) * z) / N with hcdef
  have hcz : 0 < 1 - (1 - δ) * z := by nlinarith
  have hc0 : 0 < c := div_pos hcz hN0
  have hcN : c * N = 1 - (1 - δ) * z := div_mul_cancel₀ _ hN0.ne'
  have htr1 : (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ).trace.re = N := by
    rw [trace_one, Complex.natCast_re]
  have hmul : ∀ X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      (X * ((1 - δ) • Z + c • (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ))).trace.re
        = (1 - δ) * (X * Z).trace.re + c * X.trace.re := by
    intro X
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  -- `Z` is coarse
  have hZA : regionCE (r + 1) (r' + 1) α A Z = Z := by
    have f1 : regionCE (r + 1) (r' + 1) α A Q = Q := by
      rw [hQdef, latQ]
      exact regionCE_regionPairKerProj A (r + 1) (r' + 1) α
    have f2 : regionCE (r + 1) (r' + 1) α A Q' = Q' := regionCE_latQ_of_disjoint _ _ _ hdis
    calc regionCE (r + 1) (r' + 1) α A Z = regionCE (r + 1) (r' + 1) α A
          (regionCE (r + 1) (r' + 1) α A Q' * (regionCE (r + 1) (r' + 1) α A Q * σ)) := by rw [f1, f2]
      _ = Z := by rw [hEA.mul_left, hEA.mul_left, f1, f2, hcA]
  have hZA' : regionCE (r + 1) (r' + 1) α Aᶜ Z = Z := by
    have f1 : regionCE (r + 1) (r' + 1) α Aᶜ Q' = Q' := by
      rw [hQdef', latQ]
      exact regionCE_regionPairKerProj Aᶜ (r + 1) (r' + 1) α
    have f2 : regionCE (r + 1) (r' + 1) α Aᶜ Q = Q := regionCE_latQ_of_disjoint _ _ _ hdis.symm
    calc regionCE (r + 1) (r' + 1) α Aᶜ Z = regionCE (r + 1) (r' + 1) α Aᶜ
          (regionCE (r + 1) (r' + 1) α Aᶜ Q' * (regionCE (r + 1) (r' + 1) α Aᶜ Q * σ)) := by rw [f1, f2]
      _ = Z := by rw [hEA'.mul_left, hEA'.mul_left, f1, f2, hcA']
  -- pair projectors that contain a whole part vanish on `Z`
  have hkill : ∀ (B S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      latQ (q := q) (r + 1) (r' + 1) α B * Z = Z → latPair (q := q) α (S ∪ B) i j * Z = 0 := by
    intro B S i j hB
    have h0 : latPair (q := q) α B i j * latQ (r + 1) (r' + 1) α B = 0 := by
      have h1 := congrArg conjTranspose (latQ_mul_latPair (α := α) hq1 B i j)
      rwa [conjTranspose_mul, conjTranspose_latPair, conjTranspose_latQ, conjTranspose_zero] at h1
    have h2 : latPair (q := q) α (S ∪ B) i j = latPair α (S \ B) i j * latPair α B i j := by
      rw [latPair_mul_of_disjoint hq1 Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    rw [h2, ← hB, Matrix.mul_assoc, ← Matrix.mul_assoc (latPair α B i j), h0, Matrix.zero_mul, Matrix.mul_zero]
  have hQZ : Q * Z = Z := by
    rw [hZ, ← Matrix.mul_assoc, hQQc, Matrix.mul_assoc, hY, ← Matrix.mul_assoc Q Q, hQQ]
  have hQZ' : Q' * Z = Z := by rw [hZ, ← Matrix.mul_assoc, hQQ']
  -- one part at a time
  have hstep : ∀ (B S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      latQ (q := q) (r + 1) (r' + 1) α B * Z = Z → regionCE (r + 1) (r' + 1) α B Z = Z →
        0 ≤ (latPair (q := q) α (S \ B) i j * Z).trace.re →
        (latPair (q := q) α S i j * Z).trace.re ≤ bellU q (S ∩ B) * (latPair (q := q) α (S \ B) i j * Z).trace.re := by
    intro B S i j hB hB' h0
    obtain ⟨a, b, -, ha, -, -, -, hX⟩ := win_regionCE_latPair_gen (α := α) hq S B i j
    have h1 : (latPair (q := q) α S i j * Z).trace = (regionCE (r + 1) (r' + 1) α B (latPair α S i j) * Z).trace := by
      rw [(isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B).trace_mul, hB']
    rw [h1, hX, win_re_trace_combo, hkill B S i j hB, trace_zero, Complex.zero_re, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right ha h0
  have hcapZ : ∀ (S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair (q := q) α S i j * Z).trace.re ≤ bellU q S * z := by
    intro S i j
    have hnn : ∀ S : Finset (Fin n), 0 ≤ (latPair (q := q) α S i j * Z).trace.re :=
      fun S => Rqc.re_trace_mul_nonneg (posSemidef_latPair α hq1 S i j) hZ0
    have h1 := hstep A S i j hQZ hZA (hnn _)
    have h2 := hstep Aᶜ (S \ A) i j hQZ' hZA' (hnn _)
    have h3 : (S \ A) \ Aᶜ = ∅ := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.notMem_empty, iff_false]
      tauto
    have h4 : (S \ A) ∩ Aᶜ = S \ A := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
      tauto
    rw [h3, h4, latPair_empty hq1, Matrix.one_mul, ← hz] at h2
    have h5 : bellU q S = bellU q (S ∩ A) * bellU q (S \ A) := by
      rw [mul_comm, ← win_bellU_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
    rw [h5, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (win_bellU_pos hq1 _).le)
  refine ⟨(1 - δ) • Z + c • 1, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := (PosDef.one.smul hc0).add_posSemidef (hZ0.smul (show 0 ≤ 1 - δ by linarith))
    rwa [add_comm (c • _) _] at h1
  · have := hmul 1
    rw [Matrix.one_mul, Matrix.one_mul, htr1, ← hz, hcN] at this
    rw [this]
    ring
  · rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hZA, hEA.map_one]
  · rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hZA', hEA'.map_one]
  · intro S i j
    have h1 : (latPair (q := q) α S i j).trace.re = bellU q S * N := by
      rw [win_trace_latPair hq1, Complex.re_ofReal_mul, Complex.natCast_re]
    rw [hmul, h1]
    have h2 := mul_le_mul_of_nonneg_left (hcapZ S i j) (show 0 ≤ 1 - δ by linarith)
    have h3 : c * (bellU q S * N) = bellU q S * (1 - (1 - δ) * z) := by rw [← hcN]; ring
    rw [h3]
    linarith
  · intro M hM hM1
    rw [hmul]
    have h1 := win_re_trace_effect hM hM1 hW0
    have h2 := win_re_trace_effect hM hM1 hW0'
    have h3 := win_re_trace_effect hM hM1 hZ0
    have h4 := win_re_trace_effect hM hM1 (PosSemidef.one)
    rw [Matrix.mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re] at h1 h2
    rw [Matrix.mul_one, htr1] at h4
    rw [← hz] at h2 h3
    rw [htr] at h1
    have h5 : 0 ≤ c * M.trace.re := mul_nonneg hc0.le h4.1
    have h6 : c * M.trace.re ≤ 1 - (1 - δ) * z := (mul_le_mul_of_nonneg_left h4.2 hc0.le).trans_eq hcN
    have h7 : δ * (M * Z).trace.re ≤ δ := by
      have := mul_le_mul_of_nonneg_left (h3.2.trans hz1) hδ0.le
      linarith
    have h8 : 0 ≤ δ * (M * Z).trace.re := mul_nonneg hδ0.le h3.1
    have h9 : δ * z ≤ δ := by
      have := mul_le_mul_of_nonneg_left hz1 hδ0.le
      linarith
    have e1 : (1 - δ) * (M * Z).trace.re = (M * Z).trace.re - δ * (M * Z).trace.re := by ring
    have e2 : 1 - (1 - δ) * z = 1 - z + δ * z := by ring
    rw [e2] at h6
    rw [e1, abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h5, h6, h7, h8, h9, hzw, hδ2]

end Bell

end StrongKDesign

end
