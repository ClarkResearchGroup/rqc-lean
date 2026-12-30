import Misc.Designs.Sharpenings.MatchingStrongAdditive.PartialTranspose
import Misc.Designs.Sharpenings.MatchingsHoles.Layer

/-!
# The pattern of a pair of copies and the support chain

For a forward copy `i` and a conjugate copy `j` the *pattern* is the random set `V` of the sites where the pair is not in the
maximally entangled state. `patOp α i j F = Σ_V F(V) E_V`, where `E_V` is the projection for the pattern `V`. Under a gate the
pattern changes as the support of a pair of copies does, so an averaged layer acts on `F` by `layerOp`.

## Main results

* `patOp_disjoint`: the pair projection `latPair` is the event that the pattern avoids a set;
* **`re_trace_patOp_mul_matchOut`**: `tr (patOp F · Φ_T X) = tr (patOp (layerOp^T F) · X)`;
* `re_trace_patOp_mul_le`: for a typical positive semidefinite `Y` only the values of `F` on large sets count.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- `Σ_V F(V) E_V`, where `E_V` projects onto the pattern `V` of the copies `i` and `j`. -/
def patOp (i : Fin (r + 1)) (j : Fin (r' + 1)) (F : Finset (Fin n) → ℝ) : SecOp n q (r + 1) (r' + 1) α :=
  ∑ V : Finset (Fin n), F V • ∑ U ∈ V.powerset, ((-1 : ℝ) ^ U.card) • latPair α (Vᶜ ∪ U) i j

/-- The indicator of the sets with at most `x` sites. -/
def smallInd (x : ℝ) (V : Finset (Fin n)) : ℝ := if (V.card : ℝ) ≤ x then 1 else 0

/-! ## Inclusion and exclusion -/

section Moebius

theorem sum_powerset_neg_one (s : Finset (Fin n)) : ∑ m ∈ s.powerset, (-1 : ℝ) ^ m.card = if s = ∅ then 1 else 0 := by
  have h2 := Finset.sum_powerset_neg_one_pow_card (x := s)
  have h3 : ∑ m ∈ s.powerset, (-1 : ℝ) ^ m.card = ((∑ m ∈ s.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h3, h2]
  by_cases h : s = ∅
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_one]
  · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

variable (n) in
/-- The indicator that two sets are disjoint. -/
def disjM : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := Matrix.of fun W S => if Disjoint W S then 1 else 0

variable (n) in
/-- The coefficients in the definition of `patOp`. -/
def mobM : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun S V => ∑ U ∈ V.powerset, if Vᶜ ∪ U = S then (-1 : ℝ) ^ U.card else 0

theorem disjM_apply (W S : Finset (Fin n)) : disjM n W S = if Disjoint W S then 1 else 0 := rfl

theorem mobM_apply (S V : Finset (Fin n)) :
    mobM n S V = ∑ U ∈ V.powerset, if Vᶜ ∪ U = S then (-1 : ℝ) ^ U.card else 0 := rfl

theorem disjoint_compl_union_iff (W V U : Finset (Fin n)) : Disjoint W (Vᶜ ∪ U) ↔ W ⊆ V ∧ Disjoint W U := by
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_compl, not_or, not_not]
  constructor
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 hx⟩

theorem disjM_mul_mobM_sum (W V : Finset (Fin n)) : ∑ S, disjM n W S * mobM n S V =
    ∑ U ∈ V.powerset, (-1 : ℝ) ^ U.card * (if Disjoint W (Vᶜ ∪ U) then (1 : ℝ) else 0) := by
  have h2 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), disjM n W S * mobM n S V = ∑ U ∈ V.powerset,
      if Vᶜ ∪ U = S then (-1 : ℝ) ^ U.card * (if Disjoint W S then (1 : ℝ) else 0) else 0 := by
    intro S _
    rw [disjM_apply, mobM_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases h : Vᶜ ∪ U = S
    · rw [ite_eq_left h, ite_eq_left h, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem disjM_mul_mobM : disjM n * mobM n = 1 := by
  ext W V
  rw [Matrix.mul_apply, disjM_mul_mobM_sum, Matrix.one_apply]
  by_cases hWV : W ⊆ V
  · have h3 : ∑ U ∈ V.powerset, (-1 : ℝ) ^ U.card * (if Disjoint W (Vᶜ ∪ U) then (1 : ℝ) else 0) =
        ∑ U ∈ (V \ W).powerset, (-1 : ℝ) ^ U.card := by
      have h4 : ∑ U ∈ (V \ W).powerset, (-1 : ℝ) ^ U.card = ∑ U ∈ (V \ W).powerset,
          (-1 : ℝ) ^ U.card * (if Disjoint W (Vᶜ ∪ U) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have h5 := Finset.subset_sdiff.1 (Finset.mem_powerset.1 hU)
        rw [ite_eq_left ((disjoint_compl_union_iff W V U).2 ⟨hWV, h5.2.symm⟩), mul_one]
      rw [h4]
      symm
      refine Finset.sum_subset (Finset.powerset_mono.2 Finset.sdiff_subset) fun U hU hU' => ?_
      have h6 : ¬ Disjoint W (Vᶜ ∪ U) := fun h => hU' (Finset.mem_powerset.2 (Finset.subset_sdiff.2
        ⟨Finset.mem_powerset.1 hU, ((disjoint_compl_union_iff W V U).1 h).2.symm⟩))
      rw [ite_eq_right h6, mul_zero]
    rw [h3, sum_powerset_neg_one]
    by_cases h : W = V
    · have h7 : V \ W = ∅ := by rw [h, Finset.sdiff_self]
      rw [ite_eq_left h, ite_eq_left h7]
    · have h7 : V \ W ≠ ∅ := fun h8 => h (Finset.Subset.antisymm hWV (Finset.sdiff_eq_empty_iff_subset.1 h8))
      rw [ite_eq_right h, ite_eq_right h7]
  · have h9 : W ≠ V := fun h => hWV (h ▸ Finset.Subset.refl _)
    rw [ite_eq_right h9]
    refine Finset.sum_eq_zero fun U _ => ?_
    have h6 : ¬ Disjoint W (Vᶜ ∪ U) := fun h => hWV ((disjoint_compl_union_iff W V U).1 h).1
    rw [ite_eq_right h6, mul_zero]

theorem mobM_mul_disjM : mobM n * disjM n = 1 := mul_eq_one_comm.1 disjM_mul_mobM

/-- Every function of the pattern is a combination of the indicators of `Disjoint V S`. -/
theorem exists_disj_coeff (F : Finset (Fin n) → ℝ) : ∃ c : Finset (Fin n) → ℝ,
    ∀ V, F V = ∑ S, c S * (if Disjoint V S then (1 : ℝ) else 0) := by
  refine ⟨fun S => ∑ V, F V * mobM n S V, fun W => ?_⟩
  change F W = ∑ S, (∑ V, F V * mobM n S V) * (if Disjoint W S then (1 : ℝ) else 0)
  have h1 : ∀ V ∈ (Finset.univ : Finset (Finset (Fin n))),
      F V * (if W = V then (1 : ℝ) else 0) = ∑ S, F V * (disjM n W S * mobM n S V) := by
    intro V _
    rw [← Finset.mul_sum, ← Matrix.mul_apply, disjM_mul_mobM, Matrix.one_apply]
  have h2 : F W = ∑ V, F V * (if W = V then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single W]
    · rw [ite_eq_left rfl, mul_one]
    · intro V _ hV
      rw [ite_eq_right (Ne.symm hV), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ W) h
  rw [h2, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [disjM_apply]
  ring

end Moebius

variable {α} (i : Fin (r + 1)) (j : Fin (r' + 1))

/-! ## The algebra of the pattern operators -/

variable (α) in
/-- The operator of the pattern `V`. -/
def patE (V : Finset (Fin n)) : SecOp n q (r + 1) (r' + 1) α :=
  ∑ U ∈ V.powerset, ((-1 : ℝ) ^ U.card) • latPair α (Vᶜ ∪ U) i j

omit [Fintype α] in
theorem patOp_def (F : Finset (Fin n) → ℝ) : patOp (q := q) α i j F = ∑ V : Finset (Fin n), F V • patE α i j V := rfl

omit [Fintype α] in
theorem patOp_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (G : ι → Finset (Fin n) → ℝ) :
    patOp (q := q) α i j (fun V => ∑ S ∈ s, c S * G S V) = ∑ S ∈ s, c S • patOp α i j (G S) := by
  simp only [patOp_def, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype α] in
theorem patOp_add (F G : Finset (Fin n) → ℝ) :
    patOp (q := q) α i j (fun V => F V + G V) = patOp α i j F + patOp α i j G := by
  simp only [patOp_def, add_smul, Finset.sum_add_distrib]

omit [Fintype α] in
theorem patOp_smul (c : ℝ) (F : Finset (Fin n) → ℝ) :
    patOp (q := q) α i j (fun V => c * F V) = c • patOp α i j F := by
  simp only [patOp_def, Finset.smul_sum, smul_smul]

omit [Fintype α] in
theorem patE_eq_sum (V : Finset (Fin n)) :
    patE (q := q) α i j V = ∑ T, mobM n T V • latPair α T i j := by
  have h1 : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))), mobM n T V • latPair (q := q) α T i j =
      ∑ U ∈ V.powerset, (if Vᶜ ∪ U = T then (-1 : ℝ) ^ U.card else 0) • latPair α T i j := by
    intro T _
    rw [mobM_apply, Finset.sum_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold patE
  refine Finset.sum_congr rfl fun U _ => ?_
  symm
  rw [Finset.sum_eq_single (Vᶜ ∪ U)]
  · rw [ite_eq_left rfl]
  · intro T _ hT
    rw [ite_eq_right (Ne.symm hT), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype α] in
/-- The pair projection on `S` is the event that the pattern avoids `S`. -/
theorem patOp_disjoint (S : Finset (Fin n)) :
    patOp (q := q) α i j (fun V => if Disjoint V S then 1 else 0) = latPair α S i j := by
  have h1 : ∀ V ∈ (Finset.univ : Finset (Finset (Fin n))), (if Disjoint V S then (1 : ℝ) else 0) •
      patE (q := q) α i j V = ∑ T, (mobM n T V * disjM n V S) • latPair α T i j := by
    intro V _
    rw [patE_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [smul_smul, disjM_apply, mul_comm]
  rw [patOp_def, Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
      ∑ V, (mobM n T V * disjM n V S) • latPair (q := q) α T i j =
        (if T = S then (1 : ℝ) else 0) • latPair α T i j := by
    intro T _
    rw [← Finset.sum_smul, ← Matrix.mul_apply, mobM_mul_disjM, Matrix.one_apply]
  rw [Finset.sum_congr rfl h2, Finset.sum_eq_single S]
  · rw [ite_eq_left rfl, one_smul]
  · intro T _ hT
    rw [ite_eq_right hT, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype α] in
theorem patOp_eq_sum {F c : Finset (Fin n) → ℝ} (hc : ∀ V, F V = ∑ S, c S * (if Disjoint V S then (1 : ℝ) else 0)) :
    patOp (q := q) α i j F = ∑ S, c S • latPair α S i j := by
  have e : F = fun V => ∑ S, c S * (if Disjoint V S then (1 : ℝ) else 0) := funext hc
  rw [e, patOp_sum_mul i j Finset.univ c fun S V => if Disjoint V S then (1 : ℝ) else 0]
  exact Finset.sum_congr rfl fun S _ => by rw [patOp_disjoint]

omit [Fintype α] in
theorem patOp_one (hq : 1 ≤ q) : patOp (n := n) (q := q) α i j (fun _ => 1) = 1 := by
  have e : (fun _ : Finset (Fin n) => (1 : ℝ)) = fun V => if Disjoint V ∅ then (1 : ℝ) else 0 :=
    funext fun V => (ite_eq_left (Finset.disjoint_empty_right V)).symm
  rw [e, patOp_disjoint, latPair_empty hq]

/-- The product of the pair projections on any two sets. -/
theorem latPair_mul_latPair (hq : 1 ≤ q) (A B : Finset (Fin n)) :
    latPair (q := q) α A i j * latPair α B i j = latPair α (A ∪ B) i j := by
  have hA : latPair (q := q) α A i j = latPair α (A \ B) i j * latPair α (A ∩ B) i j := by
    rw [latPair_mul_of_disjoint hq (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : latPair (q := q) α B i j = latPair α (A ∩ B) i j * latPair α (B \ A) i j := by
    rw [Finset.inter_comm, latPair_mul_of_disjoint hq (Finset.disjoint_sdiff_inter B A).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have h1 : latPair (q := q) α A i j * latPair α B i j = latPair α A i j * latPair α (B \ A) i j := by
    calc latPair (q := q) α A i j * latPair α B i j
        = latPair α (A \ B) i j * latPair α (A ∩ B) i j * (latPair α (A ∩ B) i j * latPair α (B \ A) i j) := by
          rw [← hA, ← hB]
      _ = latPair α (A \ B) i j * (latPair α (A ∩ B) i j * latPair α (A ∩ B) i j) * latPair α (B \ A) i j := by
          simp only [Matrix.mul_assoc]
      _ = latPair α A i j * latPair α (B \ A) i j := by rw [latPair_mul_self α hq, ← hA]
  rw [h1, latPair_mul_of_disjoint hq Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

theorem disjoint_union_ind (V S T : Finset (Fin n)) : (if Disjoint V S then (1 : ℝ) else 0) *
    (if Disjoint V T then (1 : ℝ) else 0) = if Disjoint V (S ∪ T) then (1 : ℝ) else 0 := by
  by_cases h1 : Disjoint V S <;> by_cases h2 : Disjoint V T <;> simp [Finset.disjoint_union_right, h1, h2]

theorem patOp_mul (hq : 1 ≤ q) (F G : Finset (Fin n) → ℝ) :
    patOp (q := q) α i j F * patOp α i j G = patOp α i j (fun V => F V * G V) := by
  obtain ⟨c, hc⟩ := exists_disj_coeff F
  obtain ⟨d, hd⟩ := exists_disj_coeff G
  have e : (fun V => F V * G V) = fun V => ∑ S, c S * ∑ T, d T * (if Disjoint V (S ∪ T) then (1 : ℝ) else 0) := by
    funext V
    rw [hc V, hd V, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_assoc, Finset.mul_sum]
    refine congrArg (c S * ·) (Finset.sum_congr rfl fun T _ => ?_)
    rw [← disjoint_union_ind]
    ring
  rw [e, patOp_sum_mul i j Finset.univ c fun S V => ∑ T, d T * (if Disjoint V (S ∪ T) then (1 : ℝ) else 0),
    patOp_eq_sum i j hc, patOp_eq_sum i j hd, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [patOp_sum_mul i j Finset.univ d fun T V => if Disjoint V (S ∪ T) then (1 : ℝ) else 0, Matrix.smul_mul,
    Matrix.mul_sum]
  refine congrArg (c S • ·) (Finset.sum_congr rfl fun T _ => ?_)
  rw [Matrix.mul_smul, latPair_mul_latPair i j hq, patOp_disjoint]

omit [Fintype α] in
theorem conjTranspose_patOp (F : Finset (Fin n) → ℝ) : (patOp (q := q) α i j F)ᴴ = patOp α i j F := by
  obtain ⟨c, hc⟩ := exists_disj_coeff F
  rw [patOp_eq_sum i j hc, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [conjTranspose_smul, star_trivial, conjTranspose_latPair]

theorem posSemidef_patOp (hq : 1 ≤ q) {F : Finset (Fin n) → ℝ} (hF : ∀ V, 0 ≤ F V) :
    (patOp (q := q) α i j F).PosSemidef := by
  have h1 : patOp (q := q) α i j F = (patOp α i j fun V => Real.sqrt (F V))ᴴ * patOp α i j fun V => Real.sqrt (F V) := by
    rw [conjTranspose_patOp, patOp_mul i j hq]
    exact congrArg (patOp α i j) (funext fun V => (Real.mul_self_sqrt (hF V)).symm)
  rw [h1]
  exact posSemidef_conjTranspose_mul_self _

/-! ## Typical operators -/

/-- `Y` is `x`-typical if and only if the patterns with at most `x` sites do not occur. -/
theorem typ_iff_patOp (hq : 1 ≤ q) {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α} :
    Typ x Y ↔ ∀ i j, patOp α i j (smallInd x) * Y = 0 := by
  constructor
  · intro h i j
    rw [patOp_def, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun V _ => ?_
    by_cases hV : (V.card : ℝ) ≤ x
    · have h1 : patE (q := q) α i j V * Y = 0 := by
        unfold patE
        rw [Matrix.sum_mul]
        refine Finset.sum_eq_zero fun U _ => ?_
        have h2 : (Vᶜ ∪ U)ᶜ ⊆ V := by
          intro z hz
          by_contra hzV
          exact Finset.mem_compl.1 hz (Finset.mem_union_left _ (Finset.mem_compl.2 hzV))
        have h3 : (((Vᶜ ∪ U)ᶜ).card : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.card_le_card h2) hV
        rw [Matrix.smul_mul, h (Vᶜ ∪ U) i j h3, smul_zero]
      rw [Matrix.smul_mul, h1, smul_zero]
    · have h1 : smallInd x V = 0 := ite_eq_right hV
      rw [h1, zero_smul, Matrix.zero_mul]
  · intro h V i j hV
    have e : (fun W : Finset (Fin n) => if Disjoint W V then (1 : ℝ) else 0) =
        fun W => (if Disjoint W V then (1 : ℝ) else 0) * smallInd x W := by
      funext W
      by_cases hW : Disjoint W V
      · have h1 : W ⊆ Vᶜ := fun z hz => Finset.mem_compl.2 (Finset.disjoint_left.1 hW hz)
        have h2 : (W.card : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.card_le_card h1) hV
        have h3 : smallInd x W = 1 := ite_eq_left h2
        rw [h3, mul_one]
      · rw [ite_eq_right hW, zero_mul]
    rw [← patOp_disjoint i j V, e, ← patOp_mul i j hq _ (smallInd x), Matrix.mul_assoc, h i j, Matrix.mul_zero]

/-! ## One gate -/

theorem ofReal_smul_matrix {m : Type*} (x : ℝ) (M : Matrix m m ℂ) : ((x : ℝ) : ℂ) • M = x • M := by
  ext a b
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

section Gate

open Graphical

/-- `V` avoids the sites of `S` that are not in the edge `e`. -/
def OffDisj (e : Edge n) (V S : Finset (Fin n)) : Prop := ∀ z ∈ S, z ≠ e.1.1 → z ≠ e.1.2 → z ∉ V

theorem disjoint_iff_offDisj (e : Edge n) (V S : Finset (Fin n)) :
    Disjoint V S ↔ (e.1.1 ∈ S → e.1.1 ∉ V) ∧ (e.1.2 ∈ S → e.1.2 ∉ V) ∧ OffDisj e V S := by
  rw [Finset.disjoint_right]
  constructor
  · intro h
    exact ⟨fun hx => h hx, fun hy => h hy, fun z hz _ _ => h hz⟩
  · rintro ⟨h1, h2, h3⟩ z hz
    by_cases hx : z = e.1.1
    · rw [hx] at hz ⊢
      exact h1 hz
    · by_cases hy : z = e.1.2
      · rw [hy] at hz ⊢
        exact h2 hz
      · exact h3 z hz hx hy

theorem disjoint_gateS_iff (e : Edge n) (mk : Mark) (V S : Finset (Fin n)) : Disjoint (gateS e mk V) S ↔
    (e.1.1 ∈ S → ¬ (suppOut mk (bits e V)).1 = true) ∧ (e.1.2 ∈ S → ¬ (suppOut mk (bits e V)).2 = true) ∧
      OffDisj e V S := by
  rw [disjoint_iff_offDisj e]
  have h1 : e.1.1 ∈ gateS e mk V ↔ (suppOut mk (bits e V)).1 = true := mem_setPair_fst e _ _ V
  have h2 : e.1.2 ∈ gateS e mk V ↔ (suppOut mk (bits e V)).2 = true := mem_setPair_snd e _ _ V
  have h3 : OffDisj e (gateS e mk V) S ↔ OffDisj e V S :=
    forall_congr' fun z => forall_congr' fun _ => forall_congr' fun hx => forall_congr' fun hy =>
      not_congr (mem_setPair_of_ne e _ _ V hx hy)
  rw [h1, h2, h3]

theorem offDisj_erase_fst (e : Edge n) (V S : Finset (Fin n)) : OffDisj e V (S.erase e.1.1) ↔ OffDisj e V S :=
  ⟨fun h z hz hx hy => h z (Finset.mem_erase.2 ⟨hx, hz⟩) hx hy, fun h z hz hx hy =>
    h z (Finset.mem_of_mem_erase hz) hx hy⟩

theorem offDisj_erase_snd (e : Edge n) (V S : Finset (Fin n)) : OffDisj e V (S.erase e.1.2) ↔ OffDisj e V S :=
  ⟨fun h z hz hx hy => h z (Finset.mem_erase.2 ⟨hy, hz⟩) hx hy, fun h z hz hx hy =>
    h z (Finset.mem_of_mem_erase hz) hx hy⟩

theorem offDisj_insert_fst (e : Edge n) (V S : Finset (Fin n)) : OffDisj e V (insert e.1.1 S) ↔ OffDisj e V S :=
  ⟨fun h z hz hx hy => h z (Finset.mem_insert_of_mem hz) hx hy, fun h z hz hx hy =>
    h z ((Finset.mem_insert.1 hz).resolve_left hx) hx hy⟩

theorem offDisj_insert_snd (e : Edge n) (V S : Finset (Fin n)) : OffDisj e V (insert e.1.2 S) ↔ OffDisj e V S :=
  ⟨fun h z hz hx hy => h z (Finset.mem_insert_of_mem hz) hx hy, fun h z hz hx hy =>
    h z ((Finset.mem_insert.1 hz).resolve_left hy) hx hy⟩

/-- `F` after one gate of the support chain. -/
def gateFn (q : ℕ) (e : Edge n) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ := ∑ mk, wt q mk * F (gateS e mk V)

/-- One gate on the indicator of `Disjoint V S`, if the three marks give the events for `S₀`, `S₁` and `S₂`. -/
theorem gateFn_disj_eq (q : ℕ) (e : Edge n) (V S : Finset (Fin n)) {S₀ S₁ S₂ : Finset (Fin n)}
    (h0 : Disjoint (gateS e 0 V) S ↔ Disjoint V S₀) (h1 : Disjoint (gateS e 1 V) S ↔ Disjoint V S₁)
    (h2 : Disjoint (gateS e 2 V) S ↔ Disjoint V S₂) :
    gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) V =
      coefA q * (if Disjoint V S₀ then (1 : ℝ) else 0) + coefB q * (if Disjoint V S₁ then (1 : ℝ) else 0) +
        coefB q * (if Disjoint V S₂ then (1 : ℝ) else 0) := by
  have e0 : (if Disjoint (gateS e 0 V) S then (1 : ℝ) else 0) = if Disjoint V S₀ then (1 : ℝ) else 0 :=
    if_congr h0 rfl rfl
  have e1 : (if Disjoint (gateS e 1 V) S then (1 : ℝ) else 0) = if Disjoint V S₁ then (1 : ℝ) else 0 :=
    if_congr h1 rfl rfl
  have e2 : (if Disjoint (gateS e 2 V) S then (1 : ℝ) else 0) = if Disjoint V S₂ then (1 : ℝ) else 0 :=
    if_congr h2 rfl rfl
  unfold gateFn
  rw [Fin.sum_univ_three]
  change coefA q * (if Disjoint (gateS e 0 V) S then (1 : ℝ) else 0) +
    coefB q * (if Disjoint (gateS e 1 V) S then (1 : ℝ) else 0) +
      coefB q * (if Disjoint (gateS e 2 V) S then (1 : ℝ) else 0) = _
  rw [e0, e1, e2]

theorem gateFn_disj_same (q : ℕ) (e : Edge n) (V : Finset (Fin n)) {S : Finset (Fin n)}
    (h : (e.1.1 ∈ S ∧ e.1.2 ∈ S) ∨ (e.1.1 ∉ S ∧ e.1.2 ∉ S)) :
    gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) V = if Disjoint V S then (1 : ℝ) else 0 := by
  have h0 : Disjoint (gateS e 0 V) S ↔ Disjoint V S := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V S]
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
    · simp [hx, hy]
  have h1 : Disjoint (gateS e 1 V) S ↔ Disjoint V S := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V S]
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
    · simp [hx, hy]
  have h2 : Disjoint (gateS e 2 V) S ↔ Disjoint V S := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V S]
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
    · simp [hx, hy]
  rw [gateFn_disj_eq q e V S h0 h1 h2, ← add_mul, ← add_mul, coefA_add_two_coefB, one_mul]

theorem gateFn_disj_cross (q : ℕ) (e : Edge n) (V : Finset (Fin n)) {S : Finset (Fin n)} (hx : e.1.1 ∈ S)
    (hy : e.1.2 ∉ S) : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) V =
      coefB q * (if Disjoint V (S.erase e.1.1) then (1 : ℝ) else 0) +
        (coefA q + coefB q) * (if Disjoint V (insert e.1.2 S) then (1 : ℝ) else 0) := by
  have hne : e.1.2 ≠ e.1.1 := Ne.symm e.2
  have h0 : Disjoint (gateS e 0 V) S ↔ Disjoint V (insert e.1.2 S) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_insert_snd]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
  have h1 : Disjoint (gateS e 1 V) S ↔ Disjoint V (insert e.1.2 S) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_insert_snd]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
  have h2 : Disjoint (gateS e 2 V) S ↔ Disjoint V (S.erase e.1.1) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_erase_fst]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV, hne]
  rw [gateFn_disj_eq q e V S h0 h1 h2]
  ring

theorem gateFn_disj_cross' (q : ℕ) (e : Edge n) (V : Finset (Fin n)) {S : Finset (Fin n)} (hy : e.1.2 ∈ S)
    (hx : e.1.1 ∉ S) : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) V =
      coefB q * (if Disjoint V (S.erase e.1.2) then (1 : ℝ) else 0) +
        (coefA q + coefB q) * (if Disjoint V (insert e.1.1 S) then (1 : ℝ) else 0) := by
  have hne : e.1.1 ≠ e.1.2 := e.2
  have h0 : Disjoint (gateS e 0 V) S ↔ Disjoint V (insert e.1.1 S) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_insert_fst]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
  have h1 : Disjoint (gateS e 1 V) S ↔ Disjoint V (S.erase e.1.2) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_erase_snd]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV, hne]
  have h2 : Disjoint (gateS e 2 V) S ↔ Disjoint V (insert e.1.1 S) := by
    rw [disjoint_gateS_iff, disjoint_iff_offDisj e V, offDisj_insert_fst]
    by_cases hxV : e.1.1 ∈ V <;> by_cases hyV : e.1.2 ∈ V <;> simp [suppOut, bits, hx, hy, hxV, hyV]
  rw [gateFn_disj_eq q e V S h0 h1 h2]
  ring

theorem cast_coefB (q : ℕ) : ((q : ℂ) ^ 2 + 1)⁻¹ = ((coefB q : ℝ) : ℂ) := by
  rw [coefB, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one,
    one_div]

theorem cast_coefA_add_coefB (q : ℕ) : (q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1) = ((coefA q + coefB q : ℝ) : ℂ) := by
  rw [← coefP_eq, coefP, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one]

/-- A gate acts on the pair projections as on the indicators. -/
theorem gateCE_latPair_eq (hq : 2 ≤ q) (e : Edge n) (S : Finset (Fin n)) :
    gateCE (r + 1) (r' + 1) α e (latPair (q := q) α S i j) =
      patOp α i j (gateFn q e fun W => if Disjoint W S then (1 : ℝ) else 0) := by
  by_cases hx : e.1.1 ∈ S <;> by_cases hy : e.1.2 ∈ S
  · have h1 : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) = fun V => if Disjoint V S then (1 : ℝ) else 0 :=
      funext fun V => gateFn_disj_same q e V (Or.inl ⟨hx, hy⟩)
    rw [gateCE_latPair_of_subset α hq e hx hy, h1, patOp_disjoint]
  · have h1 : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) =
        fun V => coefB q * (if Disjoint V (S.erase e.1.1) then (1 : ℝ) else 0) +
          (coefA q + coefB q) * (if Disjoint V (insert e.1.2 S) then (1 : ℝ) else 0) :=
      funext fun V => gateFn_disj_cross q e V hx hy
    rw [gateCE_latPair_cross α hq e hx hy, h1, patOp_add, patOp_smul, patOp_smul, patOp_disjoint, patOp_disjoint,
      cast_coefB, cast_coefA_add_coefB, ofReal_smul_matrix, ofReal_smul_matrix]
  · have h1 : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) =
        fun V => coefB q * (if Disjoint V (S.erase e.1.2) then (1 : ℝ) else 0) +
          (coefA q + coefB q) * (if Disjoint V (insert e.1.1 S) then (1 : ℝ) else 0) :=
      funext fun V => gateFn_disj_cross' q e V hy hx
    rw [gateCE_latPair_cross' α hq e hy hx, h1, patOp_add, patOp_smul, patOp_smul, patOp_disjoint, patOp_disjoint,
      cast_coefB, cast_coefA_add_coefB, ofReal_smul_matrix, ofReal_smul_matrix]
  · have h1 : gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) = fun V => if Disjoint V S then (1 : ℝ) else 0 :=
      funext fun V => gateFn_disj_same q e V (Or.inr ⟨hx, hy⟩)
    rw [gateCE_latPair_of_not_mem α (le_trans one_le_two hq) e hx hy, h1, patOp_disjoint]

/-- **One gate** acts on the functions of the pattern by the support chain. -/
theorem gateCE_patOp (hq : 2 ≤ q) (e : Edge n) (F : Finset (Fin n) → ℝ) :
    gateCE (r + 1) (r' + 1) α e (patOp (q := q) α i j F) = patOp α i j (gateFn q e F) := by
  obtain ⟨c, hc⟩ := exists_disj_coeff F
  have h1 : gateFn q e F = fun V => ∑ S, c S * gateFn q e (fun W => if Disjoint W S then (1 : ℝ) else 0) V := by
    funext V
    unfold gateFn
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun mk _ => ?_
    ring
  rw [h1, patOp_sum_mul i j Finset.univ c fun S => gateFn q e fun W => if Disjoint W S then (1 : ℝ) else 0,
    patOp_eq_sum i j hc, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LinearMap.map_smul_of_tower, gateCE_latPair_eq i j hq]

/-- A list of gates on disjoint edges. -/
theorem trace_patOp_mul_chanList (hq : 2 ≤ q) (l : List (Edge n)) (hl : l.Pairwise fun e f => ¬ Touches e f)
    (F : Finset (Fin n) → ℝ) (X : SecOp n q (r + 1) (r' + 1) α) :
    (patOp α i j F * chanList (r + 1) (r' + 1) α l X).trace =
      (patOp α i j (fun V => suppEx q l fun φ => F (φ V)) * X).trace := by
  induction l generalizing F with
  | nil =>
    have e : (fun V => suppEx q ([] : List (Edge n)) fun φ => F (φ V)) = F :=
      funext fun V => (suppEx_nil q fun φ => F (φ V)).trans rfl
    rw [e, chanList_nil]
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    have e1 : (fun V => suppEx q (e :: l) fun φ => F (φ V)) = fun V => suppEx q l fun φ => gateFn q e F (φ V) := by
      funext V
      rw [suppEx_cons]
      unfold gateFn
      simp only [Fin.sum_univ_three, suppEx_add, suppEx_const_mul, Function.comp_apply]
    rw [chanList_cons, gateCE_comm_chanList (r + 1) (r' + 1) α hl.1, ← (isCondExp_gateCE (r + 1) (r' + 1) α e).trace_mul,
      gateCE_patOp i j hq, ih hl.2 (gateFn q e F), e1]

end Gate

theorem re_trace_patOp_mul_layerAvg (hq : 2 ≤ q) (F : Finset (Fin n) → ℝ) (X : SecOp n q (r + 1) (r' + 1) α) :
    (patOp α i j F * layerAvg (r + 1) (r' + 1) α X).trace.re = (patOp α i j (StrongDesign.layerOp q F) * X).trace.re := by
  have h1 : StrongDesign.layerOp q F = fun V => ∑ σ : Equiv.Perm (Fin n),
      (n.factorial : ℝ)⁻¹ * suppEx q (matchLayer σ) fun φ => F (φ V) := by
    funext V
    rw [← Finset.mul_sum]
    rfl
  have h2 : (n.factorial : ℂ)⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [h1, patOp_sum_mul i j Finset.univ (fun _ => (n.factorial : ℝ)⁻¹) fun (σ : Equiv.Perm (Fin n)) V =>
    suppEx q (matchLayer σ) fun φ => F (φ V)]
  unfold layerAvg
  rw [h2, ofReal_smul_matrix, Matrix.mul_smul, Matrix.mul_sum, Matrix.sum_mul, trace_smul, trace_sum, trace_sum,
    Complex.smul_re, Complex.re_sum, Complex.re_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [trace_patOp_mul_chanList i j hq _ (pairwise_matchLayer σ), Matrix.smul_mul, trace_smul, Complex.smul_re]

/-- **The averaged circuit acts on the pattern by the support chain.** -/
theorem re_trace_patOp_mul_matchOut (hq : 2 ≤ q) (F : Finset (Fin n) → ℝ) (T : ℕ) (X : SecOp n q (r + 1) (r' + 1) α) :
    (patOp α i j F * matchOut (r + 1) (r' + 1) α n T X).trace.re =
      (patOp α i j ((StrongDesign.layerOp q)^[T] F) * X).trace.re := by
  induction T generalizing F with
  | zero => exact congrArg (fun Z => (patOp α i j F * Z).trace.re) (matchOut_zero (r + 1) (r' + 1) α X)
  | succ T ih =>
    rw [matchOut_succ, re_trace_patOp_mul_layerAvg i j hq, ih, Function.iterate_succ_apply]

/-- Only the patterns with more than `x` sites occur in a typical operator. -/
theorem re_trace_patOp_mul_le (hq : 1 ≤ q) {x κ : ℝ} {F : Finset (Fin n) → ℝ} (hF : ∀ V, x < (V.card : ℝ) → F V ≤ κ)
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) (hT : Typ x Y) :
    (patOp α i j F * Y).trace.re ≤ κ * Y.trace.re := by
  obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n) → ℝ, L = fun V => 1 + -1 * smallInd x V := ⟨_, rfl⟩
  have h1 : patOp α i j L * Y = Y := by
    rw [hL, patOp_add i j (fun _ => 1) fun V => -1 * smallInd x V, patOp_smul, patOp_one i j hq, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, (typ_iff_patOp hq).1 hT i j, smul_zero, add_zero]
  have h2 : patOp α i j (fun V => F V * L V) * Y = patOp α i j F * Y := by
    rw [← patOp_mul i j hq, Matrix.mul_assoc, h1]
  have h3 : ∀ V, 0 ≤ κ * L V + -1 * (F V * L V) := by
    intro V
    have e : κ * L V + -1 * (F V * L V) = (κ - F V) * L V := by ring
    rw [e, hL]
    by_cases hV : (V.card : ℝ) ≤ x
    · have h4 : smallInd x V = 1 := ite_eq_left hV
      simp [h4]
    · have h4 : smallInd x V = 0 := ite_eq_right hV
      have h5 := hF V (not_le.1 hV)
      simp only [h4, mul_zero, add_zero, mul_one]
      linarith only [h5]
  have h6 := Rqc.re_trace_mul_nonneg (posSemidef_patOp (q := q) (α := α) i j hq h3) hY
  rw [patOp_add i j (fun V => κ * L V) fun V => -1 * (F V * L V), patOp_smul, patOp_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, h1, h2, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul] at h6
  linarith only [h6]

end StrongKDesign.MatchAdd

end
